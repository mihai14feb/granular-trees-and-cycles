# Granular trees and cycles

The two-step nilpotent Lie algebra of a graph has the vertices and edges as a basis, and the bracket of two adjacent vertices is
the edge between them. Its homology splits into pieces indexed by weights, and a graph is *granular* if every piece lives in a
single degree. P. Hanlon, A. Moon and G. Park ([arXiv:2612.37901](https://arxiv.org/abs/2612.37901)) conjecture that cycles are
granular (Conjecture 6.3) and ask which trees and forests are granular (Problem 6.1). This repository answers both questions.

**Paper:** [paper/granular-trees-and-cycles.pdf](paper/granular-trees-and-cycles.pdf) (7 pages).
**Lean:** [lean/Granular/Main.lean](lean/Granular/Main.lean).

## Results

- **Cycles.** Every cycle with at least three vertices is granular, over every field.
- **Forests, characteristic zero.** A forest is granular if and only if any two vertices of degree at least three in the same
  component are at distance exactly two.
- **Trees, characteristic zero.** A tree is granular if and only if it has at most one vertex of degree at least three, or exactly
  two such vertices and their distance is two.

| Statement | Paper | Lean 4 |
| --- | --- | --- |
| Cycles are granular, every field | Theorem 1 | `isGranular_cycleGraph` |
| Degree of the homology of a cycle, weights 1 and 2 | Theorem 1 | `cycleGraph_degree` |
| Dimension of the homology of a cycle (2 or 1), weights 1 and 2 | Theorem 1 | not yet |
| Classification of forests, characteristic zero | Theorem 2 | `isGranular_forest_iff` |
| Classification of trees, characteristic zero | Corollary 3 | `isGranular_tree_iff` |
| Necessity of the condition for forests, every field | Section 6 | `Cx.close_of_gran` |
| In characteristic p the star with 2p − 1 leaves is not granular | Remark 4 | not yet |

**Status.** Nothing here has been refereed. Hanlon, Moon and Park had proved that trees with at most one vertex of degree at
least three are granular, and had confirmed the conjecture for cycles with up to 8 vertices. A search of arXiv, Zenodo, GitHub and
the web on 24 December 2026 found no earlier answer to the two questions, but one may exist.

## Lean

[lean/Granular/GraphLie.lean](lean/Granular/GraphLie.lean) contains all definitions that the final statements need and does not
depend on the rest of the project: the Lie algebra `GraphLie K G`, the differential on its exterior algebra, a proof that it
satisfies the usual Chevalley–Eilenberg formula (`GraphLie.d_formula`), the weight pieces, and `IsGranular`.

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
- `check_char_p.py` – Remark 4 for p = 2 and p = 3.

The mathematics and the code were developed with AI assistance.
