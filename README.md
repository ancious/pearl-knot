# pearl-knot — Thirteen Pearls Are Necessary for a Nontrivial Knot

**Theorem.** Every pearl necklace with at most twelve pearls — a cyclic
sequence of congruent, nonoverlapping, consecutively tangent balls in R³ —
has unknotted string. Consequently the pearl number of every nontrivial
knot is at least 13, and 13 ≤ p(3₁) ≤ 15, improving the previous
unconditional lower bound of 11 (Maehara 2007) and advancing Problem 1.73
of the K³ problem list (the fifteen-pearls conjecture).

## Disclosure: AI-assisted work

This work was carried out with substantial AI assistance under human
direction. The analytic core of the main obstruction theorem is machine-
verified in the Lean 4 proof assistant (Mathlib), and all exact and
numerical computations are replayable from the certificate archive in
this repository. Human authors directed the research, made all
strategic decisions, and take full responsibility for the correctness
and content of the work.

## Status

- `paper/main.tex` — complete preprint manuscript; mathematically
  reviewed and revised through multiple independent verification rounds.
- `proof_lean/` — Lean 4 + Mathlib formalization of the analytic core of
  the empty-sphere obstruction (Theorem 5.1): zero `sorry`,
  `#print axioms` = {propext, Classical.choice, Quot.sound} only.
- `proof_archive/` — executable certificate archive: exact 15-pearl
  certificate with two independent implementations, cospherical boundary
  example (exact rational arithmetic), numerical stress tests.
  Run `python3 replay.py` (requires numpy/scipy/sympy).
- `outreach/` — rotating 15-pearl trefoil GIF, "why twelve pearls cannot
  knot" animation, interactive 3D viewer (single-file HTML), and the
  generator sources.

A concurrent, independently-obtained proposal of a lower bound of 14 (not
yet independently verified) was submitted on 31 Dec 2026 to the community
optimization-constants repository and is cited in the manuscript.
