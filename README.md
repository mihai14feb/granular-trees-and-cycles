# Granular trees and cycles

The two-step nilpotent Lie algebra of a graph has the vertices and edges as a basis, and the bracket of two adjacent vertices is
the edge between them. Its homology splits into pieces indexed by weights, and a graph is *granular* if every piece lives in a
single degree. P. Hanlon, A. Moon and G. Park ([arXiv:2612.37901](https://arxiv.org/abs/2612.37901)) conjecture that cycles are
granular (Conjecture 6.3) and ask which trees and forests are granular (Problem 6.1). This repository answers both questions.

**Paper:** [paper/granular-trees-and-cycles.pdf](paper/granular-trees-and-cycles.pdf) (8 pages).
**Lean:** [Main.lean](lean/Granular/Main.lean), [CycleHomology.lean](lean/Granular/CycleHomology.lean),
[StarChar.lean](lean/Granular/StarChar.lean).

## Results

- **Cycles.** Every cycle with at least three vertices is granular, over every field.
- **Forests, characteristic zero.** A forest is granular if and only if any two vertices of degree at least three in the same
  component are at distance exactly two.
- **Trees, characteristic zero.** A tree is granular if and only if it has at most one vertex of degree at least three, or exactly
  two such vertices and their distance is two.
- **Total homology of cycles.** Over every field the homology of the Lie algebra of the cycle with n vertices has dimension
  2ⁿLₙ + (2ⁿ − 4(−1)ⁿ)/3, where Lₙ is the n-th Lucas number: 36, 116, 364, 1172, 3756, 12116 for n = 3, …, 8.
- **Positive characteristic.** In characteristic p the star with 2p − 1 leaves is not granular, so the classification of trees
  needs an assumption on the characteristic.

| Statement | Paper | Lean 4 |
| --- | --- | --- |
| Cycles are granular, every field | Theorem 1 | `isGranular_cycleGraph` |
| Degree of the homology of a cycle, weights 1 and 2 | Theorem 1 | `cycleGraph_degree` |
| Dimension of the homology of a cycle (2 or 1), weights 1 and 2 | Theorem 1 | `cycleGraph_finrank` |
| Total dimension of the homology of a cycle | Theorem 13 | `cycleGraph_total` |
| Classification of forests, characteristic zero | Theorem 2 | `isGranular_forest_iff` |
| Classification of trees, characteristic zero | Corollary 3 | `isGranular_tree_iff` |
| Necessity of the condition for forests, every field | Section 6 | `Cx.close_of_gran` |
| In characteristic p the star with 2p − 1 leaves is not granular | Remark 4 | `not_isGranular_star` |

**Status.** Nothing here has been refereed. Hanlon, Moon and Park had proved that trees with at most one vertex of degree at
least three are granular, and had confirmed the conjecture for cycles with up to 8 vertices. A search of arXiv, Zenodo, GitHub, the
web and the literature on the Nicolai model on 24 December 2026 found no earlier answer to the two questions and no earlier formula
for the total homology of cycles, but they may exist. The Betti numbers of cycles with up to 8 vertices were known
([OEIS A360572](https://oeis.org/A360572)); they agree with the formula.

**Relation to physics.** The complex of a cycle is the periodic Nicolai model, a supersymmetric chain of fermions, and the complex of
a path is the open one. So the formula for cycles counts the ground states of the periodic model. For the open chain La, Schoutens and
Shadrin proved a recursion in 2018 ([arXiv:1808.02754](https://arxiv.org/abs/1808.02754)). For the periodic chain with up to 12 sites
the numbers were listed by [H. Katsura in 2019](http://park.itc.u-tokyo.ac.jp/hkatsura-lab/Talks/Busan_SUSY_lattice_upload.pdf); they
agree with the formula.

## Lean

[lean/Granular/GraphLie.lean](lean/Granular/GraphLie.lean) contains the main definitions and does not depend on the rest of the
project: the Lie algebra `GraphLie K G`, the differential on its exterior algebra, a proof that it satisfies the usual
Chevalley–Eilenberg formula (`GraphLie.d_formula`), the weight pieces, and `IsGranular`. The statements about dimensions also use
the homology as a quotient space (`HomologyAt` and `TotalHomology`, at the beginning of
[Euler.lean](lean/Granular/Euler.lean)) and the Lucas numbers (`lucas`, in [Lucas.lean](lean/Granular/Lucas.lean)).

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
- `check_char_p.py` – Remark 4 for p = 2 and p = 3.

The mathematics and the code were developed with AI assistance. The formula for the total homology of cycles and the relation to the
Nicolai model were first suggested by GPT Astra.
