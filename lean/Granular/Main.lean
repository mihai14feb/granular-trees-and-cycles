import Granular.Bridge
import Granular.Classification
import Granular.CycleGraph

/-!
# Main results

All statements are about `IsGranular K G`, which is defined in `Granular.GraphLie` with the Lie algebra of the graph and
its Chevalley–Eilenberg complex.
-/

namespace Granular
universe u v
variable (K : Type u) {V : Type v} [Field K]

/-- **Cycles are granular**, over every field. -/
theorem isGranular_cycleGraph (n : ℕ) : IsGranular K (SimpleGraph.cycleGraph (n + 3)) :=
  isGranular_iff.2 Cx.cycle_gran

/-- The degree of the homology of a cycle: if all weights are `1` or `2` and their sum is `N`, the homology can be nonzero
only in degree `N - (N + 1) / 3`, that is, for monomials with `(N + 1) / 3` edges. -/
theorem cycleGraph_degree {n : ℕ} {μ : Fin (n + 3) → ℤ} (h : ∀ i, μ i = 1 ∨ μ i = 2) {k : ℤ}
    (hk : k ≠ ∑ i, μ i - (∑ i, μ i + 1) / 3) :
    ∀ z ∈ GraphLie.piece K (SimpleGraph.cycleGraph (n + 3)) μ k, GraphLie.d z = 0 →
      ∃ y ∈ GraphLie.piece K (SimpleGraph.cycleGraph (n + 3)) μ (k + 1), GraphLie.d y = z :=
  (gcx_exact_iff μ k).1 (Cx.cycle_at h k hk)

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] [G.LocallyFinite]

/-- **Granular forests.** Over a field of characteristic zero, a forest is granular if and only if any two vertices of
degree at least three in the same component are at distance two. -/
theorem isGranular_forest_iff [CharZero K] (hG : G.IsAcyclic) : IsGranular K G ↔
    ∀ u v, u ≠ v → 3 ≤ G.degree u → 3 ≤ G.degree v → G.Reachable u v → G.dist u v = 2 :=
  isGranular_iff.trans (Cx.forest_gran_iff hG)

/-- **Granular trees.** Over a field of characteristic zero, a tree is granular if and only if it has at most one vertex
of degree at least three, or exactly two such vertices and their distance is two. -/
theorem isGranular_tree_iff [CharZero K] (hG : G.IsTree) : IsGranular K G ↔
    (∀ u v, 3 ≤ G.degree u → 3 ≤ G.degree v → u = v) ∨
    ∃ u v, u ≠ v ∧ G.dist u v = 2 ∧ ∀ w, 3 ≤ G.degree w ↔ w = u ∨ w = v :=
  isGranular_iff.trans (Cx.tree_gran_iff hG)

end Granular
