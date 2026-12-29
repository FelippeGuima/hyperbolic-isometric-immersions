# Hyperbolic isometric immersions

A Lean 4 / Mathlib (auto)formalization of the main results of Felippe Guimarães, *A proper real analytic isometric embedding of H² into R⁴ and smooth isometric immersions of Hⁿ into R²ⁿ*. [arXiv:2612.45043](https://arxiv.org/abs/2612.45043) · [Manuscript (PDF)](paper/mainv9.pdf).

## Main results

- [Theorem A](Manuscript/Planar/PlaneTheorem.lean#L34): a proper real-analytic isometric embedding of the hyperbolic plane into Euclidean four-space.
- [Corollary 7.1](Manuscript/Planar/PlaneTheorem.lean#L41): infinitely many pairwise noncongruent such embeddings in any positive-radius tube about an affine two-plane.
- [Theorem B](Manuscript/PartTwo.lean#L24): for every n ≥ 2, a smooth isometric immersion of Hⁿ into R²ⁿ with uniform bounds at every order on the second fundamental form.

The main declarations are `Manuscript.theoremA`, `Manuscript.corollary71` and `Manuscript.theoremB`. The repository also contains the supporting results and alternative proofs. Proofs may be reorganized relative to the written manuscript. The general question in Remark 10.2 and the cited optimality obstruction are not formalized.

## Verification

Lean 4.24.0 and Mathlib are pinned in the repository. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean ReviewAudit.lean
```

The solution uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. [Challenge.lean](Challenge.lean) is a separate statement reference for [Comparator](https://github.com/leanprover/comparator), with intentional placeholders; it is not imported by the solution. [comparator.json](comparator.json) specifies the statement comparison with `Immersions`. The reference was frozen after proof development.

## Author and license

Felippe Guimarães. The Lean formalization is licensed under the [Apache License, Version 2.0](LICENSE). See [CITATION.cff](CITATION.cff) for citation information.
