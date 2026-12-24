import Granular.Arc
import Granular.Shortest
import Granular.Transport
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The two reductions for graphs

`del G x` is the graph without the vertex `x`, and `contract G p r s` is the graph without `p` and with the new edge `r s`. Both
reductions keep connected graphs connected and keep the property to contain a cycle.
-/

namespace Granular
universe u v
variable {V : Type v}

/-- The graph without the vertex `p`. -/
def del (G : SimpleGraph V) (p : V) : SimpleGraph {x // x ≠ p} := G.comap Subtype.val

/-- The graph without the vertex `p`, with the edge `r s` instead. -/
def contract (G : SimpleGraph V) (p r s : V) : SimpleGraph {x // x ≠ p} where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ s(x.1, y.1) = s(r, s))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun h => h.symm) fun h => Sym2.eq_swap.trans h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {G : SimpleGraph V}

/-! ### Connected graphs and cycles -/

theorem reach_map {V' : Type*} {H : SimpleGraph V'} (g : V → V') (h : ∀ a b, G.Adj a b → g a = g b ∨ H.Adj (g a) (g b)) {a b : V} :
    G.Reachable a b → H.Reachable (g a) (g b) := by
  rintro ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons e _ ih => exact ((h _ _ e).elim (fun h => h ▸ SimpleGraph.Reachable.refl _) fun h => h.reachable).trans ih

theorem preconnected_map {V' : Type*} {H : SimpleGraph V'} (g : V → V') (hg : Function.Surjective g)
    (h : ∀ a b, G.Adj a b → g a = g b ∨ H.Adj (g a) (g b)) (hG : G.Preconnected) : H.Preconnected := by
  intro a b
  obtain ⟨a, rfl⟩ := hg a
  obtain ⟨b, rfl⟩ := hg b
  exact reach_map g h (hG a b)

/-- Every edge of `G` is a bridge if it is mapped to an edge of an acyclic graph that is not hit by the other edges. -/
theorem acyclic_of_map {V' : Type*} {H : SimpleGraph V'} (hH : H.IsAcyclic) (h : ∀ a b, G.Adj a b → ∃ g : V → V', H.Adj (g a) (g b) ∧
    ∀ c d, G.Adj c d → s(c, d) ≠ s(a, b) → g c = g d ∨ H.Adj (g c) (g d) ∧ s(g c, g d) ≠ s(g a, g b)) : G.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge] at hH ⊢
  intro a b hab
  obtain ⟨g, h1, h2⟩ := h a b hab
  rw [SimpleGraph.isBridge_iff]
  intro hr
  refine SimpleGraph.isBridge_iff.1 (hH h1) (reach_map g (fun c d hcd => ?_) hr)
  rw [SimpleGraph.deleteEdges_adj] at hcd ⊢
  exact h2 c d hcd.1 (by simpa using hcd.2)

namespace LegEnd
variable {x z w : V} (h : LegEnd G x z w)
include h

theorem del_preconnected (hG : G.Preconnected) : (del G x).Preconnected := by
  classical
  refine preconnected_map (fun v => if hv : v = x then ⟨z, h.xz.ne'⟩ else ⟨v, hv⟩) (fun v => ⟨v, by simp [v.2]⟩) (fun a b hab => ?_) hG
  by_cases ha : a = x
  · subst ha
    have := h.hx b hab; subst this
    left; simp [h.xz.ne']
  · by_cases hb : b = x
    · subst hb
      have := h.hx a hab.symm; subst this
      left; simp [h.xz.ne']
    · right; simpa [ha, hb, del] using hab

theorem del_not_acyclic (hG : ¬ G.IsAcyclic) : ¬ (del G x).IsAcyclic := by
  classical
  refine fun hd => hG (acyclic_of_map hd fun a b hab => ?_)
  have key : ∀ t : {v // v ≠ x}, (t.1 = z ∨ t.1 = w) → ∀ c d, G.Adj c d → s(c, d) ≠ s(x, z) →
      (if hv : c = x then t else ⟨c, hv⟩ : {v // v ≠ x}).1 = c ∧ (if hv : d = x then t else ⟨d, hv⟩ : {v // v ≠ x}).1 = d := by
    intro t _ c d hcd hne
    have h1 : c ≠ x := by rintro rfl; exact hne (by rw [h.hx d hcd])
    have h2 : d ≠ x := by rintro rfl; exact hne (by rw [h.hx c hcd.symm, Sym2.eq_swap])
    simp [h1, h2]
  by_cases he : s(a, b) = s(x, z)
  · refine ⟨fun v => if hv : v = x then ⟨w, h.ne.symm⟩ else ⟨z, h.xz.ne'⟩, ?_, fun c d hcd hne => Or.inl ?_⟩
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [h.xz.ne', del] using h.zw.symm
      · simpa [h.xz.ne', del] using h.zw
    · rw [he] at hne
      have h1 : c ≠ x := by rintro rfl; exact hne (by rw [h.hx d hcd])
      have h2 : d ≠ x := by rintro rfl; exact hne (by rw [h.hx c hcd.symm, Sym2.eq_swap])
      simp [h1, h2]
  · refine ⟨fun v => if hv : v = x then ⟨z, h.xz.ne'⟩ else ⟨v, hv⟩, ?_, fun c d hcd hne => ?_⟩
    · have := key ⟨z, h.xz.ne'⟩ (Or.inl rfl) a b hab he
      change G.Adj _ _
      rw [this.1, this.2]; exact hab
    · have e := key ⟨z, h.xz.ne'⟩ (Or.inl rfl) a b hab he
      by_cases he' : s(c, d) = s(x, z)
      · left
        rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h.xz.ne']
      · right
        have e' := key ⟨z, h.xz.ne'⟩ (Or.inl rfl) c d hcd he'
        refine ⟨?_, fun hs => hne ?_⟩
        · change G.Adj _ _
          rw [e'.1, e'.2]; exact hcd
        · have := congrArg (Sym2.map Subtype.val) hs
          rw [Sym2.map_mk, Sym2.map_mk, e.1, e.2, e'.1, e'.2] at this
          exact this

end LegEnd

namespace Run
variable {p₀ p₁ p₂ p₃ p₄ p₅ : V} (h : Run G p₀ p₁ p₂ p₃ p₄ p₅)
include h

theorem ne₃₄ : p₃ ≠ p₄ := h.a₃.ne
theorem ne₅₃ : p₅ ≠ p₃ := fun e => h.n₅ (by simp [e])
theorem ne₅₄ : p₅ ≠ p₄ := fun e => h.n₅ (by simp [e])
theorem ne₂₄ : p₂ ≠ p₄ := by have := h.nd; simp at this; tauto

theorem not_adj : ¬ G.Adj p₃ p₅ := fun e => by
  rcases h.h₃ _ e with e | e
  · exact h.n₅ (by simp [e])
  · exact h.n₅ (by simp [e])

theorem adj_new : (contract G p₄ p₃ p₅).Adj ⟨p₃, h.ne₃₄⟩ ⟨p₅, h.ne₅₄⟩ :=
  ⟨fun e => h.ne₅₃ (congrArg Subtype.val e).symm, Or.inr rfl⟩

/-- An edge at `p₄`. -/
theorem edge₄ {c : V} (e : G.Adj p₄ c) : c = p₃ ∨ c = p₅ := h.h₄ c e

theorem contract_preconnected (hG : G.Preconnected) : (contract G p₄ p₃ p₅).Preconnected := by
  classical
  refine preconnected_map (fun v => if hv : v = p₄ then ⟨p₅, h.ne₅₄⟩ else ⟨v, hv⟩) (fun v => ⟨v, by simp [v.2]⟩)
    (fun a b hab => ?_) hG
  by_cases ha : a = p₄
  · subst ha
    rcases h.edge₄ hab with rfl | rfl
    · right; simpa [h.ne₃₄] using h.adj_new.symm
    · left; simp [h.ne₅₄]
  · by_cases hb : b = p₄
    · subst hb
      rcases h.edge₄ hab.symm with rfl | rfl
      · right; simpa [h.ne₃₄] using h.adj_new
      · left; simp [h.ne₅₄]
    · right
      simp only [ha, hb, dite_false]
      exact ⟨fun e => hab.ne (congrArg Subtype.val e), Or.inl hab⟩

theorem contract_not_acyclic (hG : ¬ G.IsAcyclic) : ¬ (contract G p₄ p₃ p₅).IsAcyclic := by
  classical
  refine fun hd => hG (acyclic_of_map hd fun a b hab => ?_)
  -- the vertex `p₄` goes to `t`, one of the neighbours; edges without `p₄` stay the same
  have key : ∀ t : {v // v ≠ p₄}, ∀ c d, G.Adj c d → c ≠ p₄ → d ≠ p₄ →
      (contract G p₄ p₃ p₅).Adj (if hv : c = p₄ then t else ⟨c, hv⟩) (if hv : d = p₄ then t else ⟨d, hv⟩) ∧
      Sym2.map Subtype.val s((if hv : c = p₄ then t else ⟨c, hv⟩ : {v // v ≠ p₄}), (if hv : d = p₄ then t else ⟨d, hv⟩ : {v // v ≠ p₄}))
        = s(c, d) := by
    intro t c d hcd hc hd
    simp only [hc, hd, dite_false, Sym2.map_mk, and_true]
    exact ⟨fun e => hcd.ne (congrArg Subtype.val e), Or.inl hcd⟩
  have hnew : ∀ c d, G.Adj c d → s(c, d) ≠ s(p₃, p₅) := by
    intro c d hcd e
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.not_adj hcd
    · exact h.not_adj hcd.symm
  have at₄ : ∀ c d, G.Adj c d → (c ≠ p₄ ∧ d ≠ p₄) ∨ s(c, d) = s(p₃, p₄) ∨ s(c, d) = s(p₄, p₅) := by
    intro c d hcd
    by_cases hc : c = p₄
    · subst hc
      rcases h.edge₄ hcd with rfl | rfl
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr rfl)
    · by_cases hd : d = p₄
      · subst hd
        rcases h.edge₄ hcd.symm with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact Or.inl ⟨hc, hd⟩
  by_cases h45 : s(a, b) = s(p₄, p₅)
  · -- `p₄` goes to `p₃`
    refine ⟨fun v => if hv : v = p₄ then ⟨p₃, h.ne₃₄⟩ else ⟨v, hv⟩, ?_, fun c d hcd hne => ?_⟩
    · rcases Sym2.eq_iff.1 h45 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [h.ne₅₄] using h.adj_new
      · simpa [h.ne₅₄] using h.adj_new.symm
    · have hv : Sym2.map Subtype.val s((if hv : a = p₄ then ⟨p₃, h.ne₃₄⟩ else ⟨a, hv⟩ : {v // v ≠ p₄}),
          (if hv : b = p₄ then ⟨p₃, h.ne₃₄⟩ else ⟨b, hv⟩ : {v // v ≠ p₄})) = s(p₃, p₅) := by
        rcases Sym2.eq_iff.1 h45 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h.ne₅₄]
      rcases at₄ c d hcd with ⟨hc, hd⟩ | e | e
      · obtain ⟨k1, k2⟩ := key ⟨p₃, h.ne₃₄⟩ c d hcd hc hd
        exact Or.inr ⟨k1, fun e => hnew c d hcd (by rw [← k2, ← hv]; exact congrArg _ e)⟩
      · left; rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h.ne₃₄]
      · exact (hne (e.trans h45.symm)).elim
  · refine ⟨fun v => if hv : v = p₄ then ⟨p₅, h.ne₅₄⟩ else ⟨v, hv⟩, ?_, fun c d hcd hne => ?_⟩
    · rcases at₄ a b hab with ⟨ha, hb⟩ | e | e
      · exact (key ⟨p₅, h.ne₅₄⟩ a b hab ha hb).1
      · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [h.ne₃₄] using h.adj_new
        · simpa [h.ne₃₄] using h.adj_new.symm
      · exact (h45 e).elim
    · have v34 : ∀ c d, s(c, d) = s(p₃, p₄) → Sym2.map Subtype.val s((if hv : c = p₄ then ⟨p₅, h.ne₅₄⟩ else ⟨c, hv⟩ : {v // v ≠ p₄}),
          (if hv : d = p₄ then ⟨p₅, h.ne₅₄⟩ else ⟨d, hv⟩ : {v // v ≠ p₄})) = s(p₃, p₅) := by
        intro c d e
        rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h.ne₃₄]
      rcases at₄ c d hcd with ⟨hc, hd⟩ | e | e
      · obtain ⟨k1, k2⟩ := key ⟨p₅, h.ne₅₄⟩ c d hcd hc hd
        refine Or.inr ⟨k1, fun e => ?_⟩
        have e := congrArg (Sym2.map Subtype.val) e
        rw [k2] at e
        rcases at₄ a b hab with ⟨ha, hb⟩ | e' | e'
        · rw [(key ⟨p₅, h.ne₅₄⟩ a b hab ha hb).2] at e; exact hne e
        · rw [v34 a b e'] at e; exact hnew c d hcd e
        · exact h45 e'
      · right
        refine ⟨?_, fun e' => ?_⟩
        · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [h.ne₃₄] using h.adj_new
          · simpa [h.ne₃₄] using h.adj_new.symm
        · have e' := congrArg (Sym2.map Subtype.val) e'
          rw [v34 c d e] at e'
          rcases at₄ a b hab with ⟨ha, hb⟩ | e'' | e''
          · rw [(key ⟨p₅, h.ne₅₄⟩ a b hab ha hb).2] at e'; exact hnew a b hab e'.symm
          · exact hne (e.trans e''.symm)
          · exact h45 e''
      · left; rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h.ne₅₄]

end Run
end Granular
