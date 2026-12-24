import Granular.SearchCheck1
import Granular.SearchCheck2
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The search is complete

A finite connected graph with a cycle, without long legs and long runs, and without the forbidden graphs, is one of the graphs
in `baseGraphs`.
-/

namespace Granular
universe v
variable {V : Type v} {G : SimpleGraph V}

theorem table_append (hG : G.Preconnected) (hl : ∀ x z w, ¬ LegEnd G x z w) (hr : ∀ a b c d e o, ¬ Run G a b c d e o)
    (hb : ∀ q ∈ baseGraphs, sym q.1 q.2 = true → ¬ Nonempty (gph q.1 q.2 ≃g G)) {Es : List Entry} {known : List (ℕ × ℕ)}
    (h : table baseGraphs Es known = true) (hk : ∀ q ∈ known, sym q.1 q.2 = true ∧ ¬ Has G q.1 q.2) :
    ∀ q ∈ known ++ codes Es, sym q.1 q.2 = true ∧ ¬ Has G q.1 q.2 := by
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · exact hk q hq
  · obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hq
    exact table_sound hG hl hr hb Es known h hk E hE

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- A sequence of `k` different vertices in which neighbours are adjacent, also the last and the first. -/
def Closed (G : SimpleGraph V) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ f : ℕ → V, (∀ i < k, ∀ j < k, f i = f j → i = j) ∧ (∀ i, i + 1 < k → G.Adj (f i) (f (i + 1))) ∧ G.Adj (f (k - 1)) (f 0)

theorem closed_of_not_acyclic (h : ¬ G.IsAcyclic) : ∃ k, Closed G k := by
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at h
  obtain ⟨v, p, hp⟩ := h
  have h3 := hp.three_le_length
  refine ⟨p.length, h3, p.getVert, fun i hi j hj e => ?_, fun i hi => p.adj_getVert_succ (by omega), ?_⟩
  · exact hp.getVert_injOn' (by simp; omega) (by simp; omega) e
  · have := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega), p.getVert_length] at this
    simpa using this

/-- A shortest cycle has no chord. -/
theorem shortest {k : ℕ} (hk : Closed G k) (hmin : ∀ j < k, ¬ Closed G j) :
    ∃ f : ℕ → V, ∀ i j, i < j → j < k → f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ i + 1 = j ∨ i = 0 ∧ j + 1 = k) := by
  obtain ⟨h3, f, hf, h1, h2⟩ := hk
  refine ⟨f, fun i j hij hj => ⟨fun e => hij.ne (hf i (hij.trans hj) j hj e), fun ha => ?_, ?_⟩⟩
  · by_contra hc
    push Not at hc
    refine hmin (j - i + 1) (by omega) ⟨by omega, fun t => f (i + t), fun s hs t ht e => ?_, fun t ht => h1 (i + t) (by omega), ?_⟩
    · have := hf _ (by omega) _ (by omega) e; omega
    · simp only [Nat.add_sub_cancel, add_zero, Nat.add_sub_cancel' hij.le]; exact ha.symm
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact h1 i hj
    · simpa using h2.symm

/-- **The search is complete.** -/
theorem exists_base (hG : G.Preconnected) (hc : ¬ G.IsAcyclic) (hl : ∀ x z w, ¬ LegEnd G x z w)
    (hr : ∀ a b c d e o, ¬ Run G a b c d e o) (hf : ∀ q ∈ forbidden, ¬ Has G q.1 q.2) :
    ∃ q ∈ baseGraphs, sym q.1 q.2 = true ∧ Nonempty (gph q.1 q.2 ≃g G) := by
  classical
  by_contra hb
  have hb : ∀ q ∈ baseGraphs, sym q.1 q.2 = true → ¬ Nonempty (gph q.1 q.2 ≃g G) := fun q hq hs hn => hb ⟨q, hq, hs, hn⟩
  have h0 : ∀ q ∈ forbidden, sym q.1 q.2 = true ∧ ¬ Has G q.1 q.2 := fun q hq =>
    ⟨List.all_eq_true.1 sym_forbidden q hq, hf q hq⟩
  have h := table_append hG hl hr hb check6 (table_append hG hl hr hb check5 (table_append hG hl hr hb check4
    (table_append hG hl hr hb check3 (table_append hG hl hr hb check2 (table_append hG hl hr hb check1 h0)))))
  have hE : ∀ E ∈ entries, sym E.n E.m = true ∧ ¬ Has G E.n E.m := by
    intro E hE
    have : ∀ {l : List Entry}, E ∈ l → (E.n, E.m) ∈ codes l := fun hl => List.mem_map_of_mem hl
    refine h (E.n, E.m) ?_
    simp only [entries, List.mem_append] at hE ⊢
    rcases hE with ((((hE | hE) | hE) | hE) | hE) | hE <;> simp [this hE]
  have hex := closed_of_not_acyclic hc
  obtain ⟨f, hf⟩ := shortest (Nat.find_spec hex) fun j hj => Nat.find_min hex hj
  have h3 := (Nat.find_spec hex).1
  generalize Nat.find hex = k at hf h3
  by_cases hk : k ≤ 12
  · have := List.all_eq_true.1 has_cycles (k - 3) (List.mem_range.2 (by omega))
    obtain ⟨E, hE1, hE2⟩ := List.any_eq_true.1 this
    rw [Bool.and_eq_true] at hE2
    have hn : E.n = k := by have := Nat.eq_of_beq_eq_true hE2.1; omega
    refine (hE E hE1).2 ⟨f, Emb.mk' (hE E hE1).1 fun i j hij hj => ⟨(hf i j hij (hn ▸ hj)).1, ?_⟩⟩
    have := pairs_spec hE2.2 hij hj
    rw [beq_iff_eq] at this
    rw [(hf i j hij (hn ▸ hj)).2, this, Bool.or_eq_true, Bool.and_eq_true, beq_iff, beq_iff, beq_iff, hn]
  · obtain ⟨E, hE1, hE2⟩ := List.any_eq_true.1 has_path
    rw [Bool.and_eq_true] at hE2
    have hn : E.n = 12 := Nat.eq_of_beq_eq_true hE2.1
    refine (hE E hE1).2 ⟨f, Emb.mk' (hE E hE1).1 fun i j hij hj => ⟨(hf i j hij (by omega)).1, ?_⟩⟩
    have := pairs_spec hE2.2 hij hj
    rw [beq_iff_eq] at this
    rw [(hf i j hij (by omega)).2, this, beq_iff]
    omega

end Granular
