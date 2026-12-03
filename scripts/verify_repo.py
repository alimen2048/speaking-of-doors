#!/usr/bin/env python3
"""Verification suite for the speaking-of-doors repository.

Ported from the theatre-of-loneliness verifier, adapted to a LaTeX note with a
thebibliography list.

Offline checks (run on every push):

1. Typography: no em or en dashes (Unicode, or TeX `---` and `--` outside
   page ranges) in the note or in Markdown.
2. Spelling: American English in the note body and in Markdown. British
   forms fail, except words in SPELLING_ALLOWLIST; the bibliography is exempt
   (titles are kept verbatim).
3. Internal links: every relative Markdown link resolves.
4. Citations, both directions, keyed on (first surname, year):
   - every in-text "Author (YYYY)", "(Author YYYY)" or "Author's (YYYY)" has a
     bibliography entry;
   - every bibliography entry is cited with its year.
5. Labels: every \\ref and \\eqref points to a \\label.
Online check (--online; run on a schedule, not on every push):

6. For each entry with a journal or proceedings title, query Crossref and
   require the best hit to match on title similarity, year (+/- 1) and
   first-author surname. Books are reported as unchecked, never as passed.

Run `python3 scripts/verify_repo.py --self-test` to confirm that each offline
check can fail.
"""
from __future__ import annotations

import argparse
import difflib
import json
import pathlib
import re
import shutil
import sys
import tempfile
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
NOTE_REL = "note.tex"

# References that cannot be checked against Crossref. Reported as unchecked,
# never as passed. Key: (surname, year). Value: why.
ONLINE_UNINDEXED = {
    ("Arrow", "1962"): "NBER conference volume chapter, no reliable Crossref title match",
    ("Muthoo", "1999"): "book",
    ("Ozbay", "2007"): "TARK proceedings, not indexed by Crossref",
    ("Francetich", "2025"): "arXiv preprint (DataCite DOI), not indexed by Crossref",
}

_ISE_STEMS = [
    "organ", "recogn", "real", "optim", "general", "minim", "maxim", "emphas",
    "critic", "summar", "character", "priorit", "normal", "formal", "special",
    "util", "apolog", "categor", "legitim", "penal", "stabil", "symbol",
    "visual", "author", "operational", "internal", "rational", "theor",
    "conceptual", "ideal", "central", "random", "regular", "synchron",
]
BRITISH_SPELLINGS = {}
for _s in _ISE_STEMS:
    for _b, _a in [("ise", "ize"), ("ises", "izes"), ("ised", "ized"), ("ising", "izing"),
                   ("isation", "ization"), ("isations", "izations"), ("iser", "izer"),
                   ("isers", "izers")]:
        BRITISH_SPELLINGS[_s + _b] = _s + _a
for _s in ["anal", "paral", "catal"]:
    for _b, _a in [("yse", "yze"), ("yses", "yzes"), ("ysed", "yzed"), ("ysing", "yzing")]:
        BRITISH_SPELLINGS[_s + _b] = _s + _a
for _w in ["analyses", "paralyses"]:
    BRITISH_SPELLINGS.pop(_w, None)
for _s in ["behavio", "favo", "colo", "hono", "labo", "neighbo", "humo", "rumo",
           "vapo", "harbo", "endeavo", "flavo", "savio", "fervo", "rigo", "vigo", "armo"]:
    for _b, _a in [("ur", "r"), ("urs", "rs"), ("ured", "red"), ("uring", "ring"),
                   ("ural", "ral"), ("urable", "rable"), ("urite", "rite"), ("urites", "rites")]:
        BRITISH_SPELLINGS[_s + _b] = _s + _a
for _s in ["model", "label", "travel", "signal", "cancel", "counsel", "level", "fuel",
           "marvel", "channel", "tunnel", "total", "dial", "equal"]:
    for _b in ["led", "ling", "ler", "lers"]:
        BRITISH_SPELLINGS[_s + _b] = _s + _b[1:]
BRITISH_SPELLINGS.update({
    "centre": "center", "centres": "centers", "centred": "centered",
    "metre": "meter", "metres": "meters", "fibre": "fiber", "calibre": "caliber",
    "sombre": "somber", "defence": "defense", "offence": "offense",
    "licence": "license", "pretence": "pretense", "grey": "gray",
    "judgement": "judgment", "judgements": "judgments", "programme": "program",
    "programmes": "programs", "sceptic": "skeptic", "sceptical": "skeptical",
    "scepticism": "skepticism", "catalogue": "catalog", "whilst": "while",
    "amongst": "among", "learnt": "learned", "spelt": "spelled",
    "towards": "toward", "enrol": "enroll", "fulfil": "fulfill",
    "fulfilment": "fulfillment", "skilful": "skillful", "wilful": "willful",
    "ageing": "aging", "aluminium": "aluminum", "manoeuvre": "maneuver",
    "theatre": "theater", "theatres": "theaters", "practise": "practice",
    "practised": "practiced", "practising": "practicing", "cheque": "check",
    "tyre": "tire", "plough": "plow", "mould": "mold", "storey": "story",
})
# British forms allowed anyway. Key: lowercase word. Value: why.
SPELLING_ALLOWLIST: dict[str, str] = {}

DASHES = ("\u2014", "\u2013")
NAME = r"(?:von\s+|de\s+|van\s+)?(?=[^\W\d_])(?:[^\W\d_a-zß-ÿ])[^\W\d_']*(?:-[^\W\d_]+)?"
AUTHORS = rf"{NAME}(?:(?:,\s*{NAME})*\s*(?:,\s*)?(?:and|&)\s+{NAME}|\s+et\s+al\.)?"

SKIP_DIRS = {".git", ".venv", "venv", "node_modules", "__pycache__", ".lake"}


# --------------------------------------------------------------------- helpers

def rel(path: pathlib.Path, root: pathlib.Path) -> str:
    return str(path.relative_to(root))


def repo_files(root: pathlib.Path, *patterns: str) -> list[pathlib.Path]:
    out = []
    for pat in patterns:
        for path in root.rglob(pat):
            if not SKIP_DIRS.intersection(path.relative_to(root).parts):
                out.append(path)
    return out


def split_note(text: str) -> tuple[str, str]:
    """(body, bibliography) of the LaTeX note."""
    if r"\begin{thebibliography}" not in text:
        return text, ""
    body, bib = text.split(r"\begin{thebibliography}", 1)
    return body, bib


def strip_tex_comments(text: str) -> str:
    return re.sub(r"(?<!\\)%.*", "", text)


def tex_to_text(text: str) -> str:
    """Rough plain text: drop math and command names, keep their arguments."""
    text = strip_tex_comments(text)
    text = re.sub(r"\\\[.*?\\\]", " ", text, flags=re.S)
    text = re.sub(r"\$[^$]*\$", " ", text)
    text = re.sub(r"\\(?:label|ref|eqref|cite|usepackage|documentclass|begin|end|bibitem|"
                  r"newtheorem|theoremstyle|DeclareMathOperator|setlength)\*?(?:\[[^\]]*\])?\{[^}]*\}",
                  " ", text)
    text = re.sub(r"\\[A-Za-z]+\*?", " ", text)
    text = text.replace("~", " ").replace("``", '"').replace("''", '"')
    return re.sub(r"[{}]", "", text)


def fold(s: str) -> str:
    return unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode().lower()


# ---------------------------------------------------------------------- checks

def check_dashes(root: pathlib.Path) -> list[str]:
    errors = []
    for path in repo_files(root, "*.md", "*.tex") + [p for p in [root / "LICENSE"] if p.exists()]:
        text = path.read_text(encoding="utf-8")
        for lineno, line in enumerate(text.splitlines(), 1):
            if any(d in line for d in DASHES):
                errors.append(f"{rel(path, root)}:{lineno}: em or en dash")
            if path.suffix == ".tex":
                code = strip_tex_comments(line)
                if "---" in code:
                    errors.append(f"{rel(path, root)}:{lineno}: em dash (---)")
                # -- is allowed only in numeric ranges such as page numbers
                for m in re.finditer(r"(?<!-)--(?!-)", code):
                    before, after = code[:m.start()], code[m.end():]
                    if not (re.search(r"\d$", before) and re.match(r"\d", after)):
                        errors.append(f"{rel(path, root)}:{lineno}: en dash (--) outside a numeric range")
    return errors


def check_spelling(root: pathlib.Path) -> tuple[list[str], int]:
    errors, n_files = [], 0
    word_re = re.compile(r"[A-Za-z]+")
    for path in repo_files(root, "*.md", "*.tex"):
        n_files += 1
        text = path.read_text(encoding="utf-8")
        if path.suffix == ".tex":
            body, _ = split_note(text)  # bibliography titles stay verbatim
            lines = body.splitlines()
            text = "\n".join(tex_to_text(l) for l in lines)
        else:
            text = re.sub(r"```.*?```", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
            text = re.sub(r"`[^`\n]*`", "", text)
            text = re.sub(r"\]\([^)]*\)", "]", text)
        for lineno, line in enumerate(text.splitlines(), 1):
            for m in word_re.finditer(line):
                w = m.group(0).lower()
                if w in BRITISH_SPELLINGS and w not in SPELLING_ALLOWLIST:
                    errors.append(f"{rel(path, root)}:{lineno}: British spelling "
                                  f"'{m.group(0)}' (use '{BRITISH_SPELLINGS[w]}')")
    return errors, n_files


def check_links(root: pathlib.Path) -> list[str]:
    errors = []
    link_re = re.compile(r"!?\[[^\]]*\]\(([^)\s]+)\)")
    for path in repo_files(root, "*.md"):
        text = re.sub(r"```.*?```", "", path.read_text(encoding="utf-8"), flags=re.S)
        for m in link_re.finditer(text):
            target = m.group(1).partition("#")[0].strip()
            if not target or re.match(r"^[a-z]+:", target):
                continue
            if not (path.parent / urllib.parse.unquote(target)).exists():
                errors.append(f"{rel(path, root)}: broken link '{target}'")
    return errors


def check_labels(root: pathlib.Path) -> tuple[list[str], int]:
    text = strip_tex_comments((root / NOTE_REL).read_text(encoding="utf-8"))
    labels = set(re.findall(r"\\label\{([^}]+)\}", text))
    refs = re.findall(r"\\(?:ref|eqref)\{([^}]+)\}", text)
    errors = [f"{NOTE_REL}: \\ref{{{r}}} has no \\label" for r in sorted(set(refs) - labels)]
    return errors, len(refs)


def parse_bib(bib: str) -> tuple[list[dict], list[str]]:
    entries, errors = [], []
    for item in re.split(r"\\bibitem\{", bib)[1:]:
        key, _, rest = item.partition("}")
        rest = " ".join(rest.split())
        rest = re.sub(r"\\end\{thebibliography\}.*", "", rest).strip()
        m = re.match(rf"^({NAME}),.*?\((\d{{4}})\)\.\s*(.+)$", rest)
        if not m:
            errors.append(f"{NOTE_REL}: malformed bibliography entry '{key}': {rest[:80]}")
            continue
        after = m.group(3)
        # Title: text up to the first ". " followed by \emph or "In" (journal or book).
        tm = re.match(r"(.+?)\.\s+(?:\\emph|In\s)", after)
        is_book = after.startswith(r"\emph")
        entries.append({
            "key": key,
            "surname": m.group(1).split()[-1],
            "year": m.group(2),
            "title": None if is_book or not tm else tm.group(1),
            "line": rest,
        })
    return entries, errors


def find_intext(body: str) -> set[tuple[str, str]]:
    found = set()
    body = tex_to_text(body)
    pats = [
        re.compile(rf"\(\s*({AUTHORS}),?\s+(\d{{4}})"),      # (Smith 2001)
        re.compile(rf";\s*({AUTHORS}),?\s+(\d{{4}})"),       # ; Smith 2001
        re.compile(rf"({AUTHORS})(?:'s)?\s+\((\d{{4}})"),    # Smith (2001), Smith's (2001)
    ]
    for pat in pats:
        for m in pat.finditer(body):
            first = re.split(r",|\s+and\s+|\s+et\s+al\.", m.group(1).strip())[0].strip()
            found.add((first.split()[-1], m.group(2)))
    return found


def check_citations(root: pathlib.Path) -> tuple[list[str], list[dict], int]:
    body, bib = split_note((root / NOTE_REL).read_text(encoding="utf-8"))
    if not bib:
        return [f"{NOTE_REL}: no thebibliography"], [], 0
    entries, errors = parse_bib(bib)
    keys = {(e["surname"], e["year"]) for e in entries}
    cited = find_intext(body)
    for surname, year in sorted(cited):
        if (surname, year) not in keys:
            errors.append(f"{NOTE_REL}: in-text citation '{surname} ({year})' has no bibliography entry")
    for e in entries:
        if (e["surname"], e["year"]) not in cited:
            errors.append(f"{NOTE_REL}: bibliography entry '{e['surname']} ({e['year']})' is never cited")
    return errors, entries, len(cited)


# ---------------------------------------------------------------------- online

def http_get(url: str, headers: dict | None = None, retries: int = 5) -> bytes:
    last = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(url, headers=headers or {})
            with urllib.request.urlopen(req, timeout=30) as resp:
                return resp.read()
        except Exception as exc:  # noqa: BLE001
            last = exc
            wait = 3 * 2 ** attempt
            if isinstance(exc, urllib.error.HTTPError) and exc.code in (429, 503):
                ra = exc.headers.get("Retry-After", "")
                if ra.isdigit():
                    wait = max(wait, int(ra))
            if attempt < retries - 1:
                time.sleep(min(wait, 60))
    raise RuntimeError(str(last))


def similar(a: str, b: str) -> float:
    n = lambda s: " ".join(fold(s).replace(":", " ").split()).rstrip(" .")
    return difflib.SequenceMatcher(None, n(a), n(b)).ratio()


def check_online(entries: list[dict]) -> tuple[list[str], int, list[str]]:
    errors, checked, unchecked = [], 0, []
    ua = {"User-Agent": "SpeakingOfDoorsVerifier/1.0 (mailto:a.limen2048@gmail.com)"}
    for e in entries:
        label = f"{e['surname']} ({e['year']})"
        key = (e["surname"], e["year"])
        if key in ONLINE_UNINDEXED:
            unchecked.append(f"{label}: {ONLINE_UNINDEXED[key]}")
            continue
        if not e["title"]:
            unchecked.append(f"{label}: no article title")
            continue
        y = int(e["year"])
        url = (f"https://api.crossref.org/works?query.bibliographic={urllib.parse.quote(e['title'])}"
               f"&query.author={urllib.parse.quote(e['surname'])}"
               f"&filter=from-pub-date:{y - 2},until-pub-date:{y + 2}&rows=10")
        try:
            items = json.loads(http_get(url, ua)).get("message", {}).get("items", [])
        except Exception as exc:  # noqa: BLE001
            errors.append(f"{label}: Crossref lookup failed: {exc}")
            continue
        target, nearest, matched = fold(e["surname"]), None, False
        for it in items:
            score = similar(" ".join(it.get("title") or [""]), e["title"])
            year = ((it.get("issued") or {}).get("date-parts") or [[None]])[0][0]
            families = [fold(a.get("family", "")) for a in it.get("author") or []]
            if score >= 0.85 and year and abs(int(year) - y) <= 1 and (not families or target in families
                                                                        or any(target in f for f in families)):
                matched = True
                break
            if nearest is None or score > nearest[0]:
                nearest = (score, " ".join(it.get("title") or ["<none>"]), year)
        if matched:
            checked += 1
        elif nearest:
            errors.append(f"{label}: no Crossref record matches title, year and author "
                          f"(nearest: \"{nearest[1]}\", {nearest[2]}, title {nearest[0]:.2f})")
        else:
            errors.append(f"{label}: no Crossref records within {y - 2}-{y + 2}")
        time.sleep(0.5)
    return errors, checked, unchecked


# ------------------------------------------------------------------ run / test

def run_offline(root: pathlib.Path) -> tuple[list[str], dict]:
    errors = check_dashes(root) + check_links(root)
    serr, n_spell = check_spelling(root)
    lerr, n_refs = check_labels(root)
    cerr, entries, n_cites = check_citations(root)
    errors += serr + lerr + cerr
    return errors, {"n_spell": n_spell, "n_labels": n_refs, "n_cites": n_cites, "entries": entries}


SELF_TESTS = [
    # (description, file, old, new, expected substring in an error)
    ("em dash in the note", NOTE_REL, "a credible exit", "a credible exit---always", "em dash"),
    ("en dash outside a range", NOTE_REL, "a credible exit", "a credible exit -- always", "en dash"),
    ("Unicode em dash in the README", "README.md", "A short note", "A short\u2014note", "em or en dash"),
    ("British spelling in the note", NOTE_REL, "We study", "We realise and study", "British spelling"),
    ("broken relative link", "README.md", "](LICENSE)", "](MISSING)", "broken link"),
    ("dangling reference", NOTE_REL, r"Proposition~\ref{prop:late}", r"Proposition~\ref{prop:nowhere}",
     "has no \\label"),
    ("wrong year in an in-text citation", NOTE_REL, "Muthoo (1999)", "Muthoo (2000)",
     "has no bibliography entry"),
    ("bibliography entry cited nowhere", NOTE_REL, "Muthoo (1999) treats", "Another book treats",
     "never cited"),
    ("bibliography year changed", NOTE_REL, r"\bibitem{r82} Rubinstein, A. (1982)",
     r"\bibitem{r82} Rubinstein, A. (1983)", "never cited"),
]


def self_test() -> int:
    errors, _ = run_offline(ROOT)
    if errors:
        print("SELF-TEST ABORTED: the repository does not pass the offline checks:")
        for e in errors:
            print(f"  - {e}")
        return 1
    failed = 0
    for desc, relpath, old, new, expect in SELF_TESTS:
        with tempfile.TemporaryDirectory() as tmp:
            copy = pathlib.Path(tmp) / "repo"
            shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns(*SKIP_DIRS))
            target = copy / relpath
            text = target.read_text(encoding="utf-8")
            if old not in text:
                print(f"  [skip] {desc}: anchor text not found, update SELF_TESTS")
                failed += 1
                continue
            target.write_text(text.replace(old, new, 1), encoding="utf-8")
            errs, _ = run_offline(copy)
            if any(expect in e for e in errs):
                print(f"  [ok]   caught: {desc}")
            else:
                print(f"  [FAIL] missed: {desc}")
                failed += 1
    print("SELF-TEST PASSED" if not failed else f"SELF-TEST FAILED ({failed})")
    return 1 if failed else 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify the speaking-of-doors repository.")
    ap.add_argument("--online", action="store_true", help="also verify references against Crossref")
    ap.add_argument("--self-test", action="store_true", help="confirm that each offline check can fail")
    args = ap.parse_args()
    if args.self_test:
        return self_test()

    errors, stats = run_offline(ROOT)
    online_note = None
    if args.online:
        oerr, checked, unchecked = check_online(stats["entries"])
        errors += oerr
        online_note = f"{checked} references matched on title, year and author; {len(unchecked)} NOT checked online"
        for u in unchecked:
            print(f"  note: not checked online: {u}")

    if errors:
        print(f"VERIFICATION FAILED ({len(errors)}):")
        for e in errors:
            print(f"  - {e}")
        return 1
    print("All checks passed:")
    print("  - no em or en dashes in the note, Markdown or LICENSE")
    print(f"  - American spelling in {stats['n_spell']} files (bibliography exempt)")
    print("  - all relative links resolve")
    print(f"  - all {stats['n_labels']} \\ref targets exist")
    print(f"  - {stats['n_cites']} dated in-text citations and {len(stats['entries'])} bibliography "
          f"entries match in both directions")
    print(f"  - online: {online_note}" if online_note else "  - online bibliography check not run (use --online)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
