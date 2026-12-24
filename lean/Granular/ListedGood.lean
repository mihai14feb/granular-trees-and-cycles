import Granular.ListedIso
import Mathlib.Tactic.IntervalCases

/-!
# The items 2 to 11 of Theorem 16 are the graphs that can be reduced to the 39 graphs

`listed_iff_good` compares the list `Listed` with the inductive predicate `Good`.
-/

namespace Granular
open SimpleGraph
universe v
variable {V : Type v} {G : SimpleGraph V}

instance {W : Type*} [DecidableEq W] (C : SimpleGraph W) [DecidableRel C.Adj] (A : Finset W) : DecidableRel (apex C A).Adj
  | some u, some v => inferInstanceAs (Decidable (C.Adj u v))
  | some u, none => inferInstanceAs (Decidable (u ∈ A))
  | none, some u => inferInstanceAs (Decidable (u ∈ A))
  | none, none => inferInstanceAs (Decidable False)

instance : DecidableRel triTri.Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inl i, .inr j => inferInstanceAs (Decidable (i ≠ j))
  | .inr i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

instance (m : ℕ) : DecidableRel (cycleTri m).Adj := inferInstanceAs (DecidableRel (apex _ _).Adj)
instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun _ _ => decidable_of_iff _ pathGraph_adj.symm
instance : DecidableRel fan.Adj := inferInstanceAs (DecidableRel (apex _ _).Adj)

/-- The numbers of the vertices of `Option (Fin n)`: `none` is the last one. -/
def onum {n : ℕ} : Option (Fin n) → ℕ
  | some u => u
  | none => n

theorem legs_congr {W : Type*} {k : ℕ} {C : SimpleGraph W} {L L' : Fin k → W × ℕ} (e : ∀ i, L i = L' i)
    (h : Nonempty (G ≃g legs C L)) : Nonempty (G ≃g legs C L') := by
  obtain rfl : L = L' := funext e
  exact h

/-! ### The items in which all threads are legs -/

theorem mem4 : squareOppositeFam.Mem G ↔ ∃ a b c a' b' c', Nonempty (G ≃g legs (cycleGraph 4) ![(0, a), (0, b), (0, c), (2, a'), (2, b'), (2, c')]) := by
  refine (fam_iff squareOppositeFam (cycleGraph 4) ![0, 0, 0, 2, 2, 2] (fun u => u) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ⟨fun ⟨n, hn, h⟩ => ⟨n 0, n 1, n 2, n 3, n 4, n 5, legs_congr (fun i => ?_) h⟩,
      fun ⟨a, b, c, a', b', c', h⟩ => ⟨![a, b, c, a', b', c'], fun i => ?_, legs_congr (fun i => ?_) h⟩⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> exact Nat.zero_le _
  · fin_cases i <;> rfl

theorem mem5a : triangleLegsFam.Mem G ↔ ∃ a b c, Nonempty (G ≃g legs (cycleGraph 3) ![(0, a), (1, b), (2, c)]) := by
  refine (fam_iff triangleLegsFam (cycleGraph 3) ![0, 1, 2] (fun u => u) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ⟨fun ⟨n, hn, h⟩ => ⟨n 0, n 1, n 2, legs_congr (fun i => ?_) h⟩,
      fun ⟨a, b, c, h⟩ => ⟨![a, b, c], fun i => ?_, legs_congr (fun i => ?_) h⟩⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> exact Nat.zero_le _
  · fin_cases i <;> rfl

theorem mem5b : squareLegsFam.Mem G ↔ ∃ a b c d, Nonempty (G ≃g legs (cycleGraph 4) ![(0, a), (1, b), (2, c), (3, d)]) := by
  refine (fam_iff squareLegsFam (cycleGraph 4) ![0, 1, 2, 3] (fun u => u) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ⟨fun ⟨n, hn, h⟩ => ⟨n 0, n 1, n 2, n 3, legs_congr (fun i => ?_) h⟩,
      fun ⟨a, b, c, d, h⟩ => ⟨![a, b, c, d], fun i => ?_, legs_congr (fun i => ?_) h⟩⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> exact Nat.zero_le _
  · fin_cases i <;> rfl

theorem mem6a : hexagonTwoFam.Mem G ↔ ∃ a b, Nonempty (G ≃g legs (cycleGraph 6) ![(0, a + 1), (3, b + 1)]) := by
  refine (fam_iff hexagonTwoFam (cycleGraph 6) ![0, 3] (fun u => u) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ⟨fun ⟨n, hn, h⟩ => ⟨n 0 - 1, n 1 - 1, legs_congr (fun i => ?_) h⟩,
      fun ⟨a, b, h⟩ => ⟨![a + 1, b + 1], fun i => ?_, legs_congr (fun i => ?_) h⟩⟩
  · have : 1 ≤ n i := le_trans (by fin_cases i <;> decide) (hn i)
    fin_cases i <;> exact Prod.ext rfl (Nat.sub_add_cancel this).symm
  · fin_cases i <;> exact Nat.succ_le_succ (Nat.zero_le _)
  · fin_cases i <;> rfl

theorem mem6b : hexagonThreeFam.Mem G ↔ ∃ a b c, Nonempty (G ≃g legs (cycleGraph 6) ![(0, a + 1), (2, b + 1), (4, c + 1)]) := by
  refine (fam_iff hexagonThreeFam (cycleGraph 6) ![0, 2, 4] (fun u => u) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ⟨fun ⟨n, hn, h⟩ => ⟨n 0 - 1, n 1 - 1, n 2 - 1, legs_congr (fun i => ?_) h⟩,
      fun ⟨a, b, c, h⟩ => ⟨![a + 1, b + 1, c + 1], fun i => ?_, legs_congr (fun i => ?_) h⟩⟩
  · have : 1 ≤ n i := le_trans (by fin_cases i <;> decide) (hn i)
    fin_cases i <;> exact Prod.ext rfl (Nat.sub_add_cancel this).symm
  · fin_cases i <;> exact Nat.succ_le_succ (Nat.zero_le _)
  · fin_cases i <;> rfl

theorem mem8 : diamondLegsFam.Mem G ↔ ∃ a b, Nonempty (G ≃g legs (cycleTri 0) ![(some 0, a), (some 2, b)]) := by
  refine (fam_iff diamondLegsFam (cycleTri 0) ![some 0, some 2] (onum) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ⟨fun ⟨n, hn, h⟩ => ⟨n 0, n 1, legs_congr (fun i => ?_) h⟩,
      fun ⟨a, b, h⟩ => ⟨![a, b], fun i => ?_, legs_congr (fun i => ?_) h⟩⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> exact Nat.zero_le _
  · fin_cases i <;> rfl

theorem mem9a : houseBottomFam.Mem G ↔ ∃ a b, Nonempty (G ≃g legs (cycleTri 1) ![(some 2, a), (some 3, b)]) := by
  refine (fam_iff houseBottomFam (cycleTri 1) ![some 2, some 3] (onum) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ⟨fun ⟨n, hn, h⟩ => ⟨n 0, n 1, legs_congr (fun i => ?_) h⟩,
      fun ⟨a, b, h⟩ => ⟨![a, b], fun i => ?_, legs_congr (fun i => ?_) h⟩⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> exact Nat.zero_le _
  · fin_cases i <;> rfl

theorem mem9b : houseOppositeFam.Mem G ↔ ∃ a b, Nonempty (G ≃g legs (cycleTri 1) ![(some 0, a), (some 2, b)]) := by
  refine (fam_iff houseOppositeFam (cycleTri 1) ![some 0, some 2] (onum) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ⟨fun ⟨n, hn, h⟩ => ⟨n 0, n 1, legs_congr (fun i => ?_) h⟩,
      fun ⟨a, b, h⟩ => ⟨![a, b], fun i => ?_, legs_congr (fun i => ?_) h⟩⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> exact Nat.zero_le _
  · fin_cases i <;> rfl

theorem mem10 : pentagonTriangleFam.Mem G ↔ ∃ a, Nonempty (G ≃g legs (cycleTri 2) ![(some 3, a + 1)]) := by
  refine (fam_iff pentagonTriangleFam (cycleTri 2) ![some 3] (onum) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ⟨fun ⟨n, hn, h⟩ => ⟨n 0 - 1, legs_congr (fun i => ?_) h⟩,
      fun ⟨a, h⟩ => ⟨![a + 1], fun i => ?_, legs_congr (fun i => ?_) h⟩⟩
  · have : 1 ≤ n i := le_trans (by fin_cases i; decide) (hn i)
    fin_cases i; exact Prod.ext rfl (Nat.sub_add_cancel this).symm
  · fin_cases i; exact Nat.succ_le_succ (Nat.zero_le _)
  · fin_cases i; rfl

theorem mem11a : completeLegFam.Mem G ↔ ∃ a, Nonempty (G ≃g legs (completeGraph (Fin 4)) ![(0, a)]) := by
  refine (fam_iff completeLegFam (completeGraph (Fin 4)) ![0] (fun u => u) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ⟨fun ⟨n, hn, h⟩ => ⟨n 0, legs_congr (fun i => ?_) h⟩,
      fun ⟨a, h⟩ => ⟨![a], fun i => ?_, legs_congr (fun i => ?_) h⟩⟩
  · fin_cases i; rfl
  · fin_cases i; exact Nat.zero_le _
  · fin_cases i; rfl

theorem mem11b : fanLegFam.Mem G ↔ ∃ a, Nonempty (G ≃g legs fan ![(none, a)]) := by
  refine (fam_iff fanLegFam fan ![none] (onum) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ⟨fun ⟨n, hn, h⟩ => ⟨n 0, legs_congr (fun i => ?_) h⟩,
      fun ⟨a, h⟩ => ⟨![a], fun i => ?_, legs_congr (fun i => ?_) h⟩⟩
  · fin_cases i; rfl
  · fin_cases i; exact Nat.zero_le _
  · fin_cases i; rfl

theorem mem11c : threeTrianglesFam.Mem G ↔ Nonempty (G ≃g triTri) := by
  have key : ∀ l : ℕ → ℕ, l 0 = 6 → (Nonempty (G ≃g triTri) ↔ ∃ g, Is G threeTriangles l g) := fun l h0 => by
    have hN : ∀ a b, threeTriangles.Nadj l (0, a) (0, b) ↔ adj threeTriangles.m a b = true := fun a b => by simp [Sch.Nadj]
    refine iso_iff_is (Sum.elim (fun i => (0, i.1)) fun i => (0, 3 + i.1)) h0 ?_ ?_ ?_ ?_
    · rintro (i | i) <;> refine ⟨by decide +revert, ?_⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, h0] <;> omega
    · decide
    · rintro ⟨p, q⟩ ⟨h1, h2⟩
      obtain rfl : p = 0 := by simpa [threeTriangles] using h1
      simp only [h0] at h2
      by_cases hq : q < 3
      · exact ⟨Sum.inl ⟨q, hq⟩, rfl⟩
      · exact ⟨Sum.inr ⟨q - 3, by omega⟩, by simp; omega⟩
    · rintro (i | i) (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, hN] <;> decide +revert
  constructor
  · rintro ⟨l, g, -, h⟩
    exact (key l h.l0).2 ⟨g, h⟩
  · intro h
    obtain ⟨g, hg⟩ := (key (fun _ => 6) rfl).1 h
    exact ⟨_, g, fun i hi hi' => by simp [threeTrianglesFam, threeTriangles] at hi'; omega, hg⟩

/-! ### The items with a cycle of any length -/

theorem cycle_adj {n : ℕ} (u v : Fin (n + 3)) : (cycleGraph (n + 3)).Adj u v ↔
    u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 = n + 2) ∨ (v.1 = 0 ∧ u.1 = n + 2) := by
  rw [cycleGraph_adj']
  simp only [Fin.sub_def]
  have hu := u.2
  have hv := v.2
  have h1 : ∀ a b, a < n + 3 → b < n + 3 → ((n + 3 - b + a) % (n + 3) = 1 ↔ b + 1 = a ∨ (a = 0 ∧ b = n + 2)) := by
    intro a b ha hb
    by_cases h : b ≤ a
    · rw [show n + 3 - b + a = (a - b) + (n + 3) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [h1 _ _ hu hv, h1 _ _ hv hu]
  omega

theorem mem2 : cycleLegsFam.Mem G ↔ ∃ m a b c, Nonempty (G ≃g legs (cycleGraph (m + 3)) ![(0, a), (0, b), (0, c)]) := by
  have key : ∀ m a b c, Nonempty (G ≃g legs (cycleGraph (m + 3)) ![(0, a), (0, b), (0, c)]) ↔
      ∃ g, Is G cycleLegs (len [1, m + 2, a, b, c]) g := by
    intro m a b c
    refine legs_iff (r := 2) (fun u => if u.1 = 0 then (0, 0) else (1, u.1 - 1)) two_pos rfl rfl ?_ ?_ ?_ ?_ ?_
    · intro u; split_ifs <;> simp [len]; omega
    · intro u v e; dsimp only at e; ext; split_ifs at e <;> simp at e <;> omega
    · rintro ⟨p, q⟩ hp hq
      simp only at hp
      interval_cases p <;> simp [len] at hq
      · exact ⟨0, by simp [hq]⟩
      · exact ⟨⟨q + 1, by omega⟩, by simp⟩
    · intro u v
      rw [cycle_adj]
      split_ifs <;> simp [Sch.Nadj, Sch.st, Sch.en, len, cycleLegs, adj, -Fin.val_eq_zero_iff] <;> omega
    · intro i; fin_cases i <;> exact ⟨rfl, rfl, by decide⟩
  constructor
  · rintro ⟨l, g, hl, h⟩
    have h1 : 2 ≤ l 1 := hl 1 (by decide) (by decide)
    refine ⟨l 1 - 2, l 2, l 3, l 4, (key _ _ _ _).2 ⟨g, h.congr (by decide) fun i hi => ?_⟩⟩
    have hi : i < 5 := hi
    have h0 : l 0 = 1 := h.l0
    interval_cases i <;> simp [len] <;> omega
  · rintro ⟨m, a, b, c, h⟩
    obtain ⟨g, hg⟩ := (key _ _ _ _).1 h
    refine ⟨_, g, fun i hi hi' => ?_, hg⟩
    have hi' : i < 5 := hi'
    interval_cases i <;> simp [len, cycleLegsFam]

theorem mem3 : cycleTwoFam.Mem G ↔ ∃ m a b, Nonempty (G ≃g legs (cycleGraph (m + 4)) ![(0, a + 1), (2, b + 1)]) := by
  have key : ∀ m a b, Nonempty (G ≃g legs (cycleGraph (m + 4)) ![(0, a + 1), (2, b + 1)]) ↔
      ∃ g, Is G cycleTwo (len [3, m + 1, a + 1, b + 1]) g := by
    intro m a b
    refine legs_iff (r := 2) (fun u => if u.1 < 3 then (0, u.1) else (1, u.1 - 3)) two_pos rfl rfl ?_ ?_ ?_ ?_ ?_
    · intro u; split_ifs <;> simp [len] <;> omega
    · intro u v e; dsimp only at e; ext; split_ifs at e <;> simp at e <;> omega
    · rintro ⟨p, q⟩ hp hq
      simp only at hp
      interval_cases p <;> simp [len] at hq
      · exact ⟨⟨q, by omega⟩, by simp [hq]⟩
      · exact ⟨⟨q + 3, by omega⟩, by simp⟩
    · intro u v
      rw [cycle_adj]
      have hcore : ∀ a < 3, ∀ b < 3, (adj cycleTwo.m a b = true ↔ a + 1 = b ∨ b + 1 = a) := by decide
      split_ifs with h1 h2 h2
      · simp only [Sch.Nadj]; simp [hcore _ h1 _ h2]; omega
      · simp [Sch.Nadj, Sch.st, Sch.en, len, cycleTwo, -Fin.val_eq_zero_iff]; omega
      · simp [Sch.Nadj, Sch.st, Sch.en, len, cycleTwo, -Fin.val_eq_zero_iff]; omega
      · simp [Sch.Nadj, -Fin.val_eq_zero_iff]; omega
    · intro i; fin_cases i
      · exact ⟨rfl, rfl, by decide⟩
      · exact ⟨rfl, rfl, by decide⟩
  constructor
  · rintro ⟨l, g, hl, h⟩
    have h1 : 1 ≤ l 1 := hl 1 (by decide) (by decide)
    have h2 : 1 ≤ l 2 := hl 2 (by decide) (by decide)
    have h3 : 1 ≤ l 3 := hl 3 (by decide) (by decide)
    refine ⟨l 1 - 1, l 2 - 1, l 3 - 1, (key _ _ _).2 ⟨g, h.congr (by decide) fun i hi => ?_⟩⟩
    have hi : i < 4 := hi
    have h0 : l 0 = 3 := h.l0
    interval_cases i <;> simp [len] <;> omega
  · rintro ⟨m, a, b, h⟩
    obtain ⟨g, hg⟩ := (key _ _ _).1 h
    refine ⟨_, g, fun i hi hi' => ?_, hg⟩
    have hi' : i < 4 := hi'
    interval_cases i <;> simp [len, cycleTwoFam]

theorem mem7 : cycleTriangleFam.Mem G ↔ ∃ m, Nonempty (G ≃g cycleTri m) := by
  have key : ∀ m, Nonempty (G ≃g cycleTri m) ↔ ∃ g, Is G cycleTriangle (len [3, m + 1]) g := by
    intro m
    let ν : Option (Fin (m + 3)) → ℕ × ℕ := fun x => x.elim (0, 2) fun u => if u.1 < 2 then (0, u.1) else (1, u.1 - 2)
    have hcore : ∀ a < 3, ∀ b < 3, (adj cycleTriangle.m a b = true ↔ a ≠ b) := by decide
    refine iso_iff_is ν rfl ?_ ?_ ?_ ?_
    · rintro (_ | u)
      · exact ⟨two_pos, by simp [ν, len]⟩
      · simp only [ν, Option.elim]; split_ifs <;> simp [Sch.Val, len, cycleTriangle] <;> omega
    · rintro (_ | u) (_ | v) e
      · rfl
      · simp only [ν, Option.elim] at e; split_ifs at e <;> simp at e; omega
      · simp only [ν, Option.elim] at e; split_ifs at e <;> simp at e; omega
      · simp only [ν, Option.elim] at e
        congr 1; ext; split_ifs at e <;> simp at e <;> omega
    · rintro ⟨p, q⟩ ⟨hp, hq⟩
      have hp : p < 2 := hp
      interval_cases p <;> simp [len] at hq
      · by_cases h2 : q = 2
        · exact ⟨none, by simp [ν, h2]⟩
        · exact ⟨some ⟨q, by omega⟩, by simp [ν]; omega⟩
      · exact ⟨some ⟨q + 2, by omega⟩, by simp [ν]⟩
    · have h01 : ∀ u : Fin (m + 3), u ∈ ({0, 1} : Finset (Fin (m + 3))) ↔ u.1 < 2 := fun u => by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        have h1 : (1 : Fin (m + 3)).1 = 1 := rfl
        have h0 : (0 : Fin (m + 3)).1 = 0 := rfl
        rw [h0, h1]; omega
      rintro (_ | u) (_ | v)
      · simp [ν, Sch.Nadj, cycleTri, apex, hcore]
      · refine (h01 v).trans ?_
        simp only [ν, Option.elim]; split_ifs with h
        · simp only [Sch.Nadj]; simp [hcore 2 (by omega) v.1 (by omega), h]; omega
        · simp [Sch.Nadj, Sch.st, Sch.en, len, cycleTriangle, h]
      · refine (h01 u).trans ?_
        simp only [ν, Option.elim]; split_ifs with h
        · simp only [Sch.Nadj]; simp [hcore u.1 (by omega) 2 (by omega), h]; omega
        · simp [Sch.Nadj, Sch.st, Sch.en, len, cycleTriangle, h]
      · refine (cycle_adj u v).trans ?_
        simp only [ν, Option.elim]; split_ifs with h1 h2 h2
        · simp only [Sch.Nadj]; simp [hcore u.1 (by omega) v.1 (by omega)]; omega
        · simp [Sch.Nadj, Sch.st, Sch.en, len, cycleTriangle, -Fin.val_eq_zero_iff]; omega
        · simp [Sch.Nadj, Sch.st, Sch.en, len, cycleTriangle, -Fin.val_eq_zero_iff]; omega
        · simp [Sch.Nadj, -Fin.val_eq_zero_iff]; omega
  constructor
  · rintro ⟨l, g, hl, h⟩
    have h1 : 1 ≤ l 1 := hl 1 (by decide) (by decide)
    refine ⟨l 1 - 1, (key _).2 ⟨g, h.congr (by decide) fun i hi => ?_⟩⟩
    have hi : i < 2 := hi
    have h0 : l 0 = 3 := h.l0
    interval_cases i <;> simp [len] <;> omega
  · rintro ⟨m, h⟩
    obtain ⟨g, hg⟩ := (key _).1 h
    refine ⟨_, g, fun i hi hi' => ?_, hg⟩
    have hi' : i < 2 := hi'
    interval_cases i <;> simp [len, cycleTriangleFam] at hi ⊢

/-! ### The list -/

/-- **The graphs in the items 2 to 11 of Theorem 16 are the graphs that can be reduced to one of the 39 graphs in `baseGraphs`.** -/
theorem listed_iff_good : Listed G ↔ Good G := by
  rw [good_iff_fams]
  constructor
  · rintro (⟨m, a, b, c, f⟩ | ⟨m, a, b, f⟩ | ⟨a, b, c, a', b', c', f⟩ | ⟨a, b, c, f⟩ | ⟨a, b, c, d, f⟩ | ⟨a, b, f⟩ | ⟨a, b, c, f⟩ |
      ⟨m, f⟩ | ⟨a, b, f⟩ | ⟨a, b, f⟩ | ⟨a, b, f⟩ | ⟨a, f⟩ | ⟨a, f⟩ | ⟨a, f⟩ | ⟨f⟩)
    · exact ⟨_, by simp [fams], mem2.2 ⟨m, a, b, c, ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem3.2 ⟨m, a, b, ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem4.2 ⟨a, b, c, a', b', c', ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem5a.2 ⟨a, b, c, ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem5b.2 ⟨a, b, c, d, ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem6a.2 ⟨a, b, ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem6b.2 ⟨a, b, c, ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem7.2 ⟨m, ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem8.2 ⟨a, b, ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem9a.2 ⟨a, b, ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem9b.2 ⟨a, b, ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem10.2 ⟨a, ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem11a.2 ⟨a, ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem11b.2 ⟨a, ⟨f⟩⟩⟩
    · exact ⟨_, by simp [fams], mem11c.2 ⟨f⟩⟩
  · rintro ⟨F, hF, h⟩
    simp only [fams, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨m, a, b, c, ⟨f⟩⟩ := mem2.1 h; exact .item2 m a b c f
    · obtain ⟨m, a, b, ⟨f⟩⟩ := mem3.1 h; exact .item3 m a b f
    · obtain ⟨a, b, c, a', b', c', ⟨f⟩⟩ := mem4.1 h; exact .item4 a b c a' b' c' f
    · obtain ⟨a, b, c, ⟨f⟩⟩ := mem5a.1 h; exact .item5a a b c f
    · obtain ⟨a, b, c, d, ⟨f⟩⟩ := mem5b.1 h; exact .item5b a b c d f
    · obtain ⟨a, b, ⟨f⟩⟩ := mem6a.1 h; exact .item6a a b f
    · obtain ⟨a, b, c, ⟨f⟩⟩ := mem6b.1 h; exact .item6b a b c f
    · obtain ⟨m, ⟨f⟩⟩ := mem7.1 h; exact .item7 m f
    · obtain ⟨a, b, ⟨f⟩⟩ := mem8.1 h; exact .item8 a b f
    · obtain ⟨a, b, ⟨f⟩⟩ := mem9a.1 h; exact .item9a a b f
    · obtain ⟨a, b, ⟨f⟩⟩ := mem9b.1 h; exact .item9b a b f
    · obtain ⟨a, ⟨f⟩⟩ := mem10.1 h; exact .item10 a f
    · obtain ⟨a, ⟨f⟩⟩ := mem11a.1 h; exact .item11a a f
    · obtain ⟨a, ⟨f⟩⟩ := mem11b.1 h; exact .item11b a f
    · obtain ⟨f⟩ := mem11c.1 h; exact .item11c f

end Granular
