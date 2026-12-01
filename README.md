# Speaking of Doors

**Suppression, Awareness, and the Timing of Questions.** A short note in economic theory by A. Limen.

A player in a comfortable bilateral arrangement may bury a socially efficient discovery, because revealing it gives her partner a credible exit. A contract protecting her if she ever reveals a discovery would undo this, but her partner can sign it only once he is aware that such discoveries exist. If awareness of the category comes before discovery, protection is affordable for a wider range of the partner's search costs; if it arrives only with the discovery, the announcement is itself evidence. When players who found nothing also speak, the mass of protected disclosures depends on the supply of these empty-handed speakers, not on the mass of finders.

## Contents

| File | What it is |
|---|---|
| `Limen_Speaking_of_Doors.pdf` | The note (6 pages) |
| `note.tex` | LaTeX source |
| `SpeakingOfDoors.lean` | Lean 4 + Mathlib formalization of the algebra of every result |
| `awareness.py`, `pooling.py`, `round6.py`, `lemma.py` | Numerical checks of the closed forms (Python 3, standard library) |

## Building

The PDF:

```
pdflatex note.tex && pdflatex note.tex
```

The Lean file compiles in any Lean 4 + Mathlib project, or at <https://live.lean-lang.org/>. It contains no `sorry`, `admit` or axioms. It verifies the algebra and the equilibrium conditions; the modelling steps (that the stationary equations describe the bargaining game, and uniqueness in Proposition 4) are argued in the note.

The numerical checks:

```
python3 awareness.py && python3 pooling.py && python3 round6.py && python3 lemma.py
```

## License

© 2026 A. Limen. Licensed under the [Creative Commons Attribution-ShareAlike 4.0 International License](LICENSE).
