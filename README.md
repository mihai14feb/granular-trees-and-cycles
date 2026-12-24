# Granular trees and cycles

The two-step nilpotent Lie algebra of a graph has the vertices and edges as a basis, and the bracket of two adjacent vertices is
the edge between them. Its homology splits into pieces indexed by weights, and a graph is *granular* if every piece lives in a
single degree. P. Hanlon, A. Moon and G. Park ([arXiv:2612.37901](https://arxiv.org/abs/2612.37901)) conjecture that cycles are
granular (Conjecture 6.3) and ask which trees and forests are granular (Problem 6.1). This repository answers both questions.

**Paper:** [Granular trees and cycles: Lie algebra homology and exact ground-state degeneracy of the periodic Nicolai
model](paper/granular-trees-and-cycles.pdf) (10 pages).
**Lean:** [Main.lean](lean/Granular/Main.lean), [CycleHomology.lean](lean/Granular/CycleHomology.lean),
[Poincare.lean](lean/Granular/Poincare.lean), [Nicolai.lean](lean/Granular/Nicolai.lean),
[StarChar.lean](lean/Granular/StarChar.lean).

## Results

- **Cycles.** Every cycle with at least three vertices is granular, over every field.
- **Forests, characteristic zero.** A forest is granular if and only if any two vertices of degree at least three in the same
  component are at distance exactly two.
- **Trees, characteristic zero.** A tree is granular if and only if it has at most one vertex of degree at least three, or exactly
  two such vertices and their distance is two.
- **Total homology of cycles.** Over every field the homology of the Lie algebra of the cycle with n vertices has dimension
  2ⁿLₙ + (2ⁿ − 4(−1)ⁿ)/3, where Lₙ is the n-th Lucas number: 36, 116, 364, 1172, 3756, 12116 for n = 3, …, 8.
- **Homology of cycles in each degree.** Over every field and for n ≥ 3 the polynomial Σₖ dim Hₖ zᵏ of the cycle with n vertices is
  Sₙ(z) + Σₖ₌₀ⁿ C(n, k) c(n + k), where S₀ = 2, S₁ = 1 + z², Sₙ = (1 + z²) Sₙ₋₁ + z(1 + z)² Sₙ₋₂, and c(N) = ±z^(N − ⌊(N+1)/3⌋) with
  the minus sign exactly if 3 divides N. For n = 3 this gives 1, 3, 8, 12, 8, 3, 1.
- **Ground states of the periodic Nicolai model.** The same polynomial gives the exact ground-state degeneracy of this supersymmetric
  model of lattice fermions on 2n sites, n ≥ 3, in every sector of fixed fermion number: the coefficient of zᶠ is the number of
  linearly independent zero-energy states with f fermions. The total number is the one given above.
- **Positive characteristic.** In characteristic p the star with 2p − 1 leaves is not granular, so the classification of trees
  needs an assumption on the characteristic.

| Statement | Paper | Lean 4 |
| --- | --- | --- |
| Cycles are granular, every field | Theorem 1 | `isGranular_cycleGraph` |
| Degree of the homology of a cycle, weights 1 and 2 | Theorem 1 | `cycleGraph_degree` |
| Dimension of the homology of a cycle (2 or 1), weights 1 and 2 | Theorem 1 | `cycleGraph_finrank` |
| Total dimension of the homology of a cycle | Theorem 13 | `cycleGraph_total` |
| Dimension of the homology of a cycle in each degree | Theorem 14 | `cycleGraph_poincare` |
| Ground states of the periodic Nicolai model for each number of fermions | Corollary 15 | `nicolai_sector` |
| Number of ground states of the periodic Nicolai model | Corollary 15 | `nicolai_total` |
| Classification of forests, characteristic zero | Theorem 2 | `isGranular_forest_iff` |
| Classification of trees, characteristic zero | Corollary 3 | `isGranular_tree_iff` |
| Necessity of the condition for forests, every field | Section 6 | `Cx.close_of_gran` |
| In characteristic p the star with 2p − 1 leaves is not granular | Remark 4 | `not_isGranular_star` |

**Status.** Nothing here has been refereed. Hanlon, Moon and Park had proved that trees with at most one vertex of degree at
least three are granular, and had confirmed the conjecture for cycles with up to 8 vertices. A search of arXiv, Zenodo, GitHub, the
web and the literature on the Nicolai model on 24 December 2026 found no earlier answer to the two questions and no earlier formulas
for the homology of cycles, but they may exist. The Betti numbers of cycles with up to 8 vertices were known
([OEIS A360572](https://oeis.org/A360572)); they agree with the formulas. For paths, the same recursion as for Sₙ was known
([arXiv:2611.17014](https://arxiv.org/abs/2611.17014), Lemma 5.3).

**Relation to physics.** The complex of a cycle is the periodic Nicolai model, a supersymmetric chain of fermions, and the complex of
a path is the open one. So the formulas for cycles count the ground states of the periodic model on 2n sites, also for each number
of fermions (Corollary 15 of the paper, also verified in Lean). For the open chain La, Schoutens and Shadrin proved a recursion in 2018 ([arXiv:1808.02754](https://arxiv.org/abs/1808.02754)). For the periodic chain with up to 12 sites
the numbers were listed by [H. Katsura in 2019](http://park.itc.u-tokyo.ac.jp/hkatsura-lab/Talks/Busan_SUSY_lattice_upload.pdf); they
agree with the formula.

## Lean

[lean/Granular/GraphLie.lean](lean/Granular/GraphLie.lean) contains the main definitions and does not depend on the rest of the
project: the Lie algebra `GraphLie K G`, the differential on its exterior algebra, a proof that it satisfies the usual
Chevalley–Eilenberg formula (`GraphLie.d_formula`), the weight pieces, and `IsGranular`. The statements about dimensions also use
the homology as a quotient space (`HomologyAt` and `TotalHomology`, at the beginning of
[Euler.lean](lean/Granular/Euler.lean), and `DegreeHomology` in [Poincare.lean](lean/Granular/Poincare.lean)), the Lucas numbers
(`lucas`, in [Lucas.lean](lean/Granular/Lucas.lean)) and the polynomial of Theorem 14 (`poincare`, in
[Transfer.lean](lean/Granular/Transfer.lean)).

[lean/Granular/Fermions.lean](lean/Granular/Fermions.lean) contains the definitions for the Nicolai model and does not depend on the
rest either: the fermion operators, the canonical anticommutation relations, the supercharge and the Hamiltonian.

To check everything, run in `lean/`:

```
lake exe cache get
lake build
```

Lean and Mathlib are v4.35.0. `Granular/Audit.lean` makes the build fail if a main theorem uses a nonstandard axiom. Every module
was also checked with `leanchecker`, which replays the proofs in the Lean kernel.

## Numerical checks

The scripts in `checks/` (Python, with numpy and networkx) are independent tests, not proofs. Recorded output is in `results/`.

- `check_exact.py` – exact ranks over the rational numbers, directly from the Chevalley–Eilenberg formula: all trees with up to 7
  vertices, cycles with up to 6 vertices, and Lemma 11 on random graphs.
- `granular.py`, `check_rule.py`, `check_formula.py`, `check_lemmas.py` – larger cases, with ranks modulo a large prime.
- `check_total.py` – Theorem 13: exact ranks for n ≤ 6, the sequence A360572 for n ≤ 8, Euler characteristics for n ≤ 9.
- `check_poincare.py` – Theorem 14: homology of paths and cycles with up to 6 vertices for every weight, compared with the transfer
  matrices; the closed formula for n ≤ 40; the sequence A360572 for n ≤ 8.
- `check_nicolai.py` – Corollary 15: the Hamiltonian of the periodic Nicolai model with up to 12 sites is diagonalized for every
  number of fermions, and the zero eigenvalues are counted.
- `check_char_p.py` – Remark 4 for p = 2 and p = 3.

The mathematics and the code were developed with AI assistance. The formula for the total homology of cycles and the relation to the
Nicolai model were first suggested by GPT Astra, which also asked for the refinement by degree.
