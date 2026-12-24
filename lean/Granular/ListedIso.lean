import Granular.ListCheck
import Granular.Listed

/-!
# Graphs with legs as graphs of schemes

`legs_iff` and `fam_iff` compare the graphs `legs C L` with the graphs of schemes and families.
-/

namespace Granular
open SimpleGraph
universe u v
variable {V : Type v} {G : SimpleGraph V} {S : Sch} {l : ℕ → ℕ}

/-- If the vertices of `H` are in bijection with the names of a scheme, then the graphs of the scheme are the graphs isomorphic
to `H`. -/
theorem iso_iff_is {X : Type*} [Nonempty X] {H : SimpleGraph X} (ν : X → ℕ × ℕ) (h0 : l 0 = S.w) (hν : ∀ x, S.Val l (ν x))
    (inj : Function.Injective ν) (surj : ∀ a, S.Val l a → ∃ x, ν x = a) (hadj : ∀ x y, H.Adj x y ↔ S.Nadj l (ν x) (ν y)) :
    Nonempty (G ≃g H) ↔ ∃ g, Is G S l g := by
  constructor
  · rintro ⟨f⟩
    have key : ∀ a, S.Val l a → ν (Function.invFun ν a) = a := fun a ha => Function.invFun_eq (surj a ha)
    refine ⟨fun a => f.symm (Function.invFun ν a), h0, fun a b ha hb e => ?_, fun v => ?_, fun a b ha hb => ?_⟩
    · rw [← key a ha, f.symm.injective e, key b hb]
    · exact ⟨ν (f v), hν _, by simp [Function.leftInverse_invFun inj (f v)]⟩
    · rw [f.symm.map_adj_iff, hadj, key a ha, key b hb]
  · rintro ⟨g, h⟩
    have hb : Function.Bijective fun x => g (ν x) := by
      refine ⟨fun x y e => inj (h.inj _ _ (hν x) (hν y) e), fun v => ?_⟩
      obtain ⟨a, ha, rfl⟩ := h.surj v
      obtain ⟨x, rfl⟩ := surj a ha
      exact ⟨x, rfl⟩
    exact ⟨RelIso.symm ⟨Equiv.ofBijective _ hb, fun {x y} => (h.adj _ _ (hν x) (hν y)).trans (hadj x y).symm⟩⟩

/-- Graphs with legs: the legs are the last threads of the scheme. -/
theorem legs_iff {W : Type*} [Nonempty W] {k r : ℕ} {C : SimpleGraph W} {L : Fin k → W × ℕ} (ν : W → ℕ × ℕ) (hr : 0 < r)
    (hk : r + k = S.t.length) (h0 : l 0 = S.w) (hν : ∀ u, (ν u).1 < r ∧ (ν u).2 < l (ν u).1) (inj : Function.Injective ν)
    (surj : ∀ a : ℕ × ℕ, a.1 < r → a.2 < l a.1 → ∃ u, ν u = a) (hadj : ∀ u v, C.Adj u v ↔ S.Nadj l (ν u) (ν v))
    (hL : ∀ i : Fin k, l (r + i) = (L i).2 ∧ ν (L i).1 = (0, S.st (r + i)) ∧ S.w ≤ S.en (r + i)) :
    Nonempty (G ≃g legs C L) ↔ ∃ g, Is G S l g := by
  have side : ∀ (u : W) (i : Fin k) (j : Fin (L i).2), (u = (L i).1 ∧ j.1 = 0) ↔ S.Nadj l (ν u) (r + i, j) := by
    intro u i j
    obtain ⟨h1, h2, h3⟩ := hL i
    have hu := hν u
    have e : u = (L i).1 ↔ ν u = (0, S.st (r + i)) := by rw [← h2]; exact inj.eq_iff.symm
    rw [e]
    clear e hadj surj hL hν inj
    generalize ν u = x at hu ⊢
    obtain ⟨p, q⟩ := x
    simp only [Sch.Nadj, Prod.mk.injEq] at hu ⊢
    by_cases hp : p = 0
    · subst hp; rw [h0] at hu; grind
    · grind
  refine iso_iff_is (Sum.elim ν fun x => (r + x.1, x.2)) h0 ?_ ?_ ?_ ?_
  · rintro (u | ⟨i, j⟩)
    · exact ⟨by have := (hν u).1; simp only [Sum.elim_inl]; omega, (hν u).2⟩
    · exact ⟨by simp only [Sum.elim_inr]; omega, by simp only [Sum.elim_inr, (hL i).1]; exact j.2⟩
  · rintro (u | ⟨i, j⟩) (v | ⟨i', j'⟩) e
    · exact congrArg _ (inj e)
    · have := (hν u).1; have := congrArg Prod.fst e; simp only [Sum.elim_inl, Sum.elim_inr] at this; omega
    · have := (hν v).1; have := congrArg Prod.fst e; simp only [Sum.elim_inl, Sum.elim_inr] at this; omega
    · simp only [Sum.elim_inr, Prod.mk.injEq] at e
      obtain rfl : i = i' := Fin.ext (by omega)
      obtain rfl : j = j' := Fin.ext e.2
      rfl
  · rintro ⟨p, q⟩ ⟨h1, h2⟩
    simp only at h1 h2
    by_cases hp : p < r
    · obtain ⟨u, hu⟩ := surj (p, q) hp h2
      exact ⟨Sum.inl u, hu⟩
    · obtain ⟨i, rfl⟩ : ∃ i, p = r + i := ⟨p - r, by omega⟩
      have h3 := (hL ⟨i, by omega⟩).1
      exact ⟨Sum.inr ⟨⟨i, by omega⟩, ⟨q, by rw [← h3]; exact h2⟩⟩, rfl⟩
  · rintro (u | ⟨i, j⟩) (v | ⟨i', j'⟩)
    · exact hadj u v
    · exact side u i' j'
    · refine (side v i j).trans ?_
      have h1 := (hν v).1
      have h2 : r + i.1 ≠ 0 := by omega
      have h3 : (ν v).1 ≠ r + i.1 := by omega
      simp only [Sch.Nadj, Sum.elim_inl, Sum.elim_inr, h2, h3, h3.symm, false_and, and_false, false_or, or_false, ne_eq, not_false_eq_true,
        true_and]
    · simp only [Sch.Nadj, Sum.elim_inr, legs, Fin.ext_iff]
      grind

/-- The lengths of the threads if all threads are legs. -/
def lenOf (w : ℕ) {k : ℕ} (n : Fin k → ℕ) (i : ℕ) : ℕ := if i = 0 then w else if h : i - 1 < k then n ⟨i - 1, h⟩ else 0

/-- Families in which all threads are legs. -/
theorem fam_iff {W : Type*} [Nonempty W] {k : ℕ} (F : Fam) (C : SimpleGraph W) (s : Fin k → W) (c : W → ℕ)
    (hk : 1 + k = F.S.t.length) (hc : ∀ u, c u < F.S.w) (inj : Function.Injective c) (surj : ∀ j < F.S.w, ∃ u, c u = j)
    (hadj : ∀ u v, C.Adj u v ↔ adj F.S.m (c u) (c v) = true) (hL : ∀ i : Fin k, c (s i) = F.S.st (1 + i) ∧ F.S.w ≤ F.S.en (1 + i)) :
    F.Mem G ↔ ∃ n : Fin k → ℕ, (∀ i : Fin k, len F.p (1 + i) ≤ n i) ∧ Nonempty (G ≃g legs C fun i => (s i, n i)) := by
  have key : ∀ n : Fin k → ℕ, Nonempty (G ≃g legs C fun i => (s i, n i)) ↔ ∃ g, Is G F.S (lenOf F.S.w n) g := by
    intro n
    refine legs_iff (r := 1) (fun u => (0, c u)) one_pos hk (by simp [lenOf]) (fun u => ⟨one_pos, by simpa [lenOf] using hc u⟩)
      (fun u v e => inj (congrArg Prod.snd e)) ?_ (fun u v => by rw [hadj]; simp [Sch.Nadj]) fun i => ⟨?_, ?_, (hL i).2⟩
    · rintro ⟨p, q⟩ hp hq
      obtain rfl : p = 0 := by simp only at hp; omega
      obtain ⟨u, rfl⟩ := surj q (by simpa [lenOf] using hq)
      exact ⟨u, rfl⟩
    · have h1 : 1 + i.1 ≠ 0 := by omega
      have h2 : 1 + i.1 - 1 = i.1 := by omega
      simp [lenOf, h2]
    · simp [(hL i).1]
  constructor
  · rintro ⟨l, g, hl, h⟩
    refine ⟨fun i => l (1 + i), fun i => hl _ (by omega) (by omega), (key _).2 ⟨g, h.congr (by omega) fun i hi => ?_⟩⟩
    by_cases hi0 : i = 0
    · subst hi0; simp [lenOf, h.l0]
    · have h1 : i - 1 < k := by omega
      have h2 : 1 + (i - 1) = i := by omega
      simp [lenOf, hi0, h1, h2]
  · rintro ⟨n, hn, h⟩
    obtain ⟨g, hg⟩ := (key n).1 h
    refine ⟨_, g, fun i hi hi' => ?_, hg⟩
    have h1 : i - 1 < k := by omega
    have h2 : 1 + (i - 1) = i := by omega
    have := hn ⟨i - 1, h1⟩
    simp only [h2] at this
    simpa [lenOf, hi, h1] using this

end Granular
