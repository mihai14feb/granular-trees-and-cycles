import Granular.Bridge
import Granular.Classification
import Granular.Classify
import Granular.Components
import Granular.CycleGraph
import Granular.ListedGood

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

omit [G.LocallyFinite] in
/-- **Granular connected graphs with a cycle.** Over a field of characteristic zero, a connected graph with a cycle is granular
if and only if it can be reduced to one of the 39 graphs in `baseGraphs` by shortening legs of length at least two and arcs with
at least four inner vertices. -/
theorem isGranular_connected_iff [CharZero K] (hG : G.Connected) (hc : ¬ G.IsAcyclic) : IsGranular K G ↔ Good G :=
  isGranular_iff.trans (gran_iff_good hG.preconnected hc)

omit [G.LocallyFinite] in
/-- A graph is granular if and only if all its connected components are, over every field. -/
theorem isGranular_iff_components [∀ c : G.ConnectedComponent, Fintype c] [∀ c : G.ConnectedComponent, Fintype c.toSimpleGraph.edgeSet] :
    IsGranular K G ↔ ∀ c : G.ConnectedComponent, IsGranular K c.toSimpleGraph :=
  isGranular_iff.trans (gr_iff_components.trans (forall_congr' fun _ => isGranular_iff.symm))

omit [G.LocallyFinite] in
open Classical in
/-- **Which graphs are granular?** Over a field of characteristic zero, a graph is granular if and only if each connected component
is either a tree in which any two vertices of degree at least three are at distance two, or a graph with a cycle that can be reduced
to one of the 39 graphs in `baseGraphs`. -/
theorem isGranular_iff_classification [CharZero K] : IsGranular K G ↔ ∀ c : G.ConnectedComponent,
    (c.toSimpleGraph.IsAcyclic ∧ ∀ u v : c, u ≠ v → 3 ≤ c.toSimpleGraph.degree u → 3 ≤ c.toSimpleGraph.degree v →
      c.toSimpleGraph.dist u v = 2) ∨ ¬ c.toSimpleGraph.IsAcyclic ∧ Good c.toSimpleGraph := by
  rw [isGranular_iff_components]
  refine forall_congr' fun c => ?_
  have hc := c.connected_toSimpleGraph
  by_cases h : c.toSimpleGraph.IsAcyclic
  · rw [isGranular_forest_iff K _ h]
    simp only [h, true_and, not_true_eq_false, false_and, or_false]
    exact ⟨fun H u v huv hu hv => H u v huv hu hv (hc.preconnected u v), fun H u v huv hu hv _ => H u v huv hu hv⟩
  · rw [isGranular_connected_iff K _ hc h]
    simp [h]

omit [G.LocallyFinite] in
/-- **The explicit list for connected graphs with a cycle.** Over a field of characteristic zero, a connected graph with a cycle is
granular if and only if it is one of the graphs in the items 2 to 11 of Theorem 16, see `Listed`. -/
theorem isGranular_connected_iff_listed [CharZero K] (hG : G.Connected) (hc : ¬ G.IsAcyclic) : IsGranular K G ↔ Listed G :=
  (isGranular_connected_iff K G hG hc).trans listed_iff_good.symm

omit [G.LocallyFinite] in
open Classical in
/-- **Theorem 16.** Over a field of characteristic zero, a graph is granular if and only if each connected component is either a tree
in which any two vertices of degree at least three are at distance two, or one of the graphs in the items 2 to 11, see `Listed`. -/
theorem isGranular_iff_listed [CharZero K] : IsGranular K G ↔ ∀ c : G.ConnectedComponent,
    (c.toSimpleGraph.IsAcyclic ∧ ∀ u v : c, u ≠ v → 3 ≤ c.toSimpleGraph.degree u → 3 ≤ c.toSimpleGraph.degree v →
      c.toSimpleGraph.dist u v = 2) ∨ Listed c.toSimpleGraph := by
  constructor
  · exact fun H c => ((isGranular_iff_classification K G).1 H c).imp id fun h => listed_iff_good.2 h.2
  · rw [isGranular_iff_components]
    intro H c
    rcases H c with ⟨hc, h⟩ | h
    · exact (isGranular_forest_iff K _ hc).2 fun u v huv hu hv _ => h u v huv hu hv
    · exact isGranular_iff.2 (listed_iff_good.1 h).gran

end Granular
