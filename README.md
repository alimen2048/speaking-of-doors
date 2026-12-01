# Speaking of Doors

[![Verify](https://github.com/alimen2048/speaking-of-doors/actions/workflows/verify.yml/badge.svg)](https://github.com/alimen2048/speaking-of-doors/actions/workflows/verify.yml)

**Suppression, Awareness, and the Timing of Questions.** A short note in economic theory by A. Limen.

A player in a comfortable bilateral arrangement may bury a socially efficient discovery, because revealing it gives her partner a credible exit. A contract protecting her if she ever reveals a discovery would undo this, but her partner can sign it only once he is aware that such discoveries exist. If awareness of the category comes before discovery, protection is affordable for a wider range of the partner's search costs; if it arrives only with the discovery, the announcement is itself evidence. When players who found nothing also speak, the mass of protected disclosures depends on the supply of these empty-handed speakers, not on the mass of finders.

## Contents

| File | What it is |
|---|---|
| `Limen_Speaking_of_Doors.pdf` | The note (6 pages) |
| `note.tex` | LaTeX source |
| `SpeakingOfDoors.lean` | Lean 4 + Mathlib formalization of the algebra of every result |
| `lakefile.toml`, `lean-toolchain` | Lean project, pinned to Lean and Mathlib v4.36.0 |
| `scripts/verify_repo.py` | Citations, typography, spelling and link checks; `--online` checks the bibliography against Crossref |
| `scripts/awareness.py`, `pooling.py`, `round6.py`, `lemma.py` | Numerical checks of the closed forms (Python 3, standard library) |

## Building and checking

The PDF:

```
pdflatex note.tex && pdflatex note.tex
```

The Lean formalization, with [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get && lake build
```

It contains no `sorry`, `admit` or axioms, and also compiles at <https://live.lean-lang.org/>. It verifies the algebra and the equilibrium conditions; the modeling steps (that the stationary equations describe the bargaining game, and uniqueness in Proposition 4) are argued in the note.

The repository checks:

```
python3 scripts/verify_repo.py              # offline: citations both ways, dashes, spelling, links, labels
python3 scripts/verify_repo.py --self-test  # each offline check must be able to fail
python3 scripts/verify_repo.py --online     # bibliography against Crossref
```

The numerical checks:

```
for f in awareness pooling round6 lemma; do python3 scripts/$f.py; done
```

All of these run in GitHub Actions on every push ([`.github/workflows/verify.yml`](.github/workflows/verify.yml)); the online check runs weekly.

## License

© 2026 A. Limen. Licensed under the [Creative Commons Attribution-ShareAlike 4.0 International License](LICENSE).
