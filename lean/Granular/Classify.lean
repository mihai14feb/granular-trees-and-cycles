import Granular.Steps
import Granular.Basis
import Granular.Forbidden

/-!
# Granular connected graphs with a cycle

`gran_iff_good`: such a graph is granular over a field of characteristic zero if and only if it can be reduced to one of the
graphs in `baseGraphs`, by shortening legs and by shortening arcs with four inner vertices.
-/

namespace Granular
universe u v

/-- The graphs that can be reduced to one of the 39 graphs in `baseGraphs`. One step removes the end of a leg of length at least
two, or it replaces a path with four inner vertices of degree two by a path with three such vertices. -/
inductive Good : ∀ {V : Type v}, SimpleGraph V → Prop
  | base {V : Type v} {G : SimpleGraph V} (q : ℕ × ℕ) (hq : q ∈ baseGraphs) (f : gph q.1 q.2 ≃g G) : Good G
  | leg {V : Type v} {G : SimpleGraph V} {x z w : V} (h : LegEnd G x z w) (hG : Good (del G x)) : Good G
  | arc {V : Type v} {G : SimpleGraph V} {p₀ p₁ p₂ p₃ p₄ p₅ : V} (h : Run G p₀ p₁ p₂ p₃ p₄ p₅)
      (hG : Good (contract G p₄ p₃ p₅)) : Good G

variable {K : Type u} [Field K]

/-- **Classification, first part.** The reduced graphs are granular. -/
theorem Good.gran [CharZero K] {V : Type v} {G : SimpleGraph V} (h : Good G) : ∀ [Fintype V] [DecidableEq V], Gr K G := by
  induction h with
  | base q hq f => intro _ _; exact (Gr.iso f).1 (base_gran K q hq)
  | leg h _ ih => intro _ _; exact h.gr_iff.2 ih
  | arc h _ ih => intro _ _; exact h.gr_iff.2 ih

/-- **Classification, second part.** -/
theorem good_of_gran [CharZero K] : ∀ (n : ℕ) {V : Type v} [Fintype V] [DecidableEq V] {G : SimpleGraph V}, Fintype.card V = n →
    G.Preconnected → ¬ G.IsAcyclic → Gr K G → Good G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G hn hG hc H
  have hlt : ∀ x : V, Fintype.card {v // v ≠ x} < n := fun x => by
    rw [← hn]; exact Fintype.card_subtype_lt (x := x) (by simp)
  by_cases hl : ∃ x z w, LegEnd G x z w
  · obtain ⟨x, z, w, h⟩ := hl
    exact Good.leg h (ih _ (hlt x) rfl (h.del_preconnected hG) (h.del_not_acyclic hc) (h.gr_iff.1 H))
  by_cases hr : ∃ a b c d e o, Run G a b c d e o
  · obtain ⟨a, b, c, d, e, o, h⟩ := hr
    exact Good.arc h (ih _ (hlt e) rfl (h.contract_preconnected hG) (h.contract_not_acyclic hc) (h.gr_iff.1 H))
  push Not at hl hr
  obtain ⟨q, hq, -, ⟨f⟩⟩ := exists_base hG hc hl hr fun q hq ⟨g, hg⟩ => by
    obtain ⟨e⟩ := hg.embedding (List.all_eq_true.1 sym_forbidden q hq)
    exact forbidden_not_gran K q hq (H.of_embedding e)
  exact Good.base q hq f

/-- **Granular connected graphs with a cycle.** -/
theorem gran_iff_good [CharZero K] {V : Type v} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Preconnected)
    (hc : ¬ G.IsAcyclic) : Gr K G ↔ Good G := ⟨good_of_gran _ rfl hG hc, fun h => h.gran⟩

end Granular
