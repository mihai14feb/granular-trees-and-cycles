import Granular.Betti
import Granular.Forest
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Algebra.CharP.Defs

/-!
# Stars in positive characteristic

Over a field of characteristic `p > 0` the star with `2 p - 1` leaves is not granular. The weight is `p` at the centre and
`1` at the leaves. The Euler characteristic of this piece is zero by symmetry, so a granular star would have no homology
there. But the sum of all monomials that contain the variable of the centre and exactly `p - 1` edges is a cycle: the
coefficients of its boundary are equal to `p`. It is not a boundary, because the piece is zero in higher degrees.
-/

namespace Granular
universe u v
open Module SimpleGraph
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]

theorem exists_of_finrank_eq_zero {M A : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M] {d : M →ₗ[K] M}
    {W : A → ℤ → Submodule K M} {μ : A} {k : ℤ} (h : finrank K (HomologyAt d W μ k) = 0) :
    ∀ z ∈ W μ k, d z = 0 → ∃ y ∈ W μ (k + 1), d y = z := by
  intro z hz dz
  have h1 : Subsingleton (HomologyAt d W μ k) := finrank_zero_iff.1 h
  have h2 := eq_top_iff.1 (Submodule.Quotient.subsingleton_iff.1 h1) (Submodule.mem_top (x := ⟨z, dz, hz⟩))
  obtain ⟨y, hy, e⟩ := h2
  exact ⟨y, hy, e⟩

namespace Cx
open Poly
variable {C D X : Cx K V} {r p : V} {T : Finset V}

/-- What we need to know about a star with centre `r` and leaves `T`. The element `S j` is the sum of all monomials with
the variable of `r` and exactly `j` edges, and `S' j` is the same without the variable of `r`. -/
structure StarData (C : Cx K V) (r : V) (T : Finset V) : Prop where
  seq : ∃ (S S' : ℕ → C.M) (ε : K), (∀ j, C.d (S j) = (ε * ((j + 1 : ℕ) : K)) • S' (j + 1)) ∧ (∀ j, C.ann r (S j) = ε • S' j) ∧
    (∀ j ≤ T.card, S j ≠ 0) ∧ ∀ (j : ℕ) (μ : V → ℤ), μ r = j + 1 → (∀ t ∈ T, μ t = 1) → (∀ t ∉ T, t ≠ r → μ t = 0) →
      S j ∈ C.W μ (T.card + 1)
  top : ∀ (μ : V → ℤ) (k : ℤ), (∀ t ∈ T, μ t = 1) → T.card + 1 < k → ∀ x ∈ C.W μ k, x = 0
  chi : ∃ P, HasChi C P ∧ (∀ q ∉ T, q ≠ r → Avoid q P) ∧ ∀ μ ν : V → ℤ, (∀ t ∈ T, μ t = 1 ∧ ν t = 1) →
    (∀ t ∉ T, t ≠ r → μ t = 0 ∧ ν t = 0) → μ r + ν r = T.card + 1 → P.coeff μ + P.coeff ν = 0

theorem StarData.of_eqv (h : StarData D r T) (e : Eqv C D) : StarData C r T := by
  obtain ⟨f⟩ := e.symm
  obtain ⟨S, S', ε, h1, h2, h3, h4⟩ := h.seq
  obtain ⟨P, hP, h5⟩ := h.chi
  refine ⟨⟨fun j => f.e (S j), fun j => f.e (S' j), ε, fun j => ?_, fun j => ?_, fun j hj h0 => ?_, fun j μ a b c => ?_⟩,
    fun μ k hμ hk x hx => ?_, P, hP.of_eqv e, h5⟩
  · rw [← f.hd, h1, map_smul]
  · rw [← f.ha, h2, map_smul]
  · exact h3 j hj (f.e.injective (h0.trans (map_zero f.e).symm))
  · exact (f.hW _ _ _).2 (h4 j μ a b c)
  · obtain ⟨y, rfl⟩ := f.e.surjective x
    rw [h.top μ k hμ hk y ((f.hW _ _ _).1 hx), map_zero]

theorem starData_pt : StarData ((pt : Cx K V).addVertex r) r ∅ := by
  classical
  have W1 : ∀ {μ : V → ℤ} {k : ℤ} {x : K}, x ∈ (pt : Cx K V).W μ k → ¬ (μ = 0 ∧ k = 0) → x = 0 := by
    intro μ k x hx h
    have : (pt : Cx K V).W μ k = (⊥ : Submodule K K) := by simp only [pt]; exact ite_eq_right h
    rw [this] at hx
    exact (Submodule.mem_bot K).1 hx
  let S : ℕ → ((pt : Cx K V).addVertex r).M := fun j => Nat.casesOn j ((0 : K), (1 : K)) fun _ => 0
  let S' : ℕ → ((pt : Cx K V).addVertex r).M := fun j => Nat.casesOn j ((1 : K), (0 : K)) fun _ => 0
  refine ⟨⟨S, S', 1, fun j => ?_, fun j => ?_, fun j hj h0 => ?_, fun j μ a b c => ?_⟩, fun μ k _ hk x hx => ?_,
    fv r * 1, pt_chi.addVertex r, fun q _ hq μ hμ => ?_, fun μ ν _ h hr => ?_⟩
  · have h : ∀ x, ((pt : Cx K V).addVertex r).d x = 0 := by
      rintro ⟨m, n⟩
      change ((0 : K), -(0 : K)) = ((0 : K), (0 : K))
      rw [neg_zero]
    exact (h _).trans (smul_zero _).symm
  · cases j with
    | zero => exact (addVertex_ann_self (pt : Cx K V) r (0 : K) (1 : K)).trans (one_smul K _).symm
    | succ j => exact (map_zero _).trans (smul_zero _).symm
  · obtain rfl : j = 0 := by simpa using hj
    exact one_ne_zero (α := K) (congrArg Prod.snd h0)
  · cases j with
    | zero =>
      have e : μ - Pi.single r 1 = 0 := by
        funext t
        by_cases ht : t = r
        · subst ht; simp [a]
        · simp [ht, c t (by simp) ht]
      refine ⟨Submodule.zero_mem _, ?_⟩
      change (1 : K) ∈ (if _ then ⊤ else ⊥ : Submodule K K)
      rw [ite_eq_left ⟨e, by simp⟩]; exact Submodule.mem_top
    | succ j => exact Submodule.zero_mem _
  · obtain ⟨m, n⟩ := x
    simp only [Finset.card_empty, Nat.cast_zero, zero_add] at hk
    exact Prod.ext (W1 hx.1 fun h => by omega) (W1 hx.2 fun h => by omega)
  · have h1 : (1 : Poly V) = ((1 : ℤ) : Poly V) := Int.cast_one.symm
    rw [coeff_fv_mul, h1, coeff_int, coeff_int] at hμ
    by_contra hq'
    refine hμ ?_
    rw [ite_eq_right fun e => hq' (by rw [e]; rfl), ite_eq_right fun e => hq' ?_, sub_zero]
    simpa [hq] using congrFun e q
  · have h1 : (1 : Poly V) = ((1 : ℤ) : Poly V) := Int.cast_one.symm
    have e : ν = Pi.single r 1 - μ := by
      funext t
      by_cases ht : t = r
      · subst ht; simp at hr ⊢; omega
      · simp [ht, h t (by simp) ht]
    have e1 : (Pi.single r 1 - μ = 0) ↔ μ - Pi.single r 1 = 0 := by rw [sub_eq_zero, sub_eq_zero, eq_comm]
    have e2 : (Pi.single r 1 - μ - Pi.single r 1 = 0) ↔ μ = 0 := by rw [sub_sub_cancel_left, neg_eq_zero]
    rw [coeff_fv_mul, coeff_fv_mul, h1, coeff_int, coeff_int, coeff_int, coeff_int, e]
    simp only [e1, e2]; ring

theorem StarData.hang (h : StarData X r T) (hf : X.Free p) (hr : r ∉ T) (hpr : p ≠ r) (hp : p ∉ T) :
    StarData (X.hang p r) r (insert p T) := by
  obtain ⟨S, S', ε, h1, h2, h3, h4⟩ := h.seq
  obtain ⟨P, hP, h5, h6⟩ := h.chi
  have hT : ∀ {t}, t ∈ T → t ≠ p ∧ t ≠ r := fun ht => ⟨fun e => hp (e ▸ ht), fun e => hr (e ▸ ht)⟩
  have hd : ∀ a b c e : X.M, (X.hang p r).d ((a, b), (c, e)) = ((X.d a, -X.d b), (-X.d c - X.ann r b, X.d e)) :=
    hang_d hf hpr.symm
  have ha : ∀ a b c e : X.M, (X.hang p r).ann r ((a, b), (c, e)) = ((X.ann r a, -X.ann r b), (-X.ann r c, X.ann r e)) := by
    intro a b c e
    rw [addEdge_ann, addVertex_ann_ne _ _ _ _ hpr.symm, addVertex_ann_ne _ _ _ _ hpr.symm]; simp
  let R : (ℕ → X.M) → ℕ → (X.hang p r).M := fun S j => ((0, S j), (Nat.casesOn j 0 S, 0))
  refine ⟨⟨R S, R S', -ε, fun j => ?_, fun j => ?_, fun j hj h0 => ?_, fun j μ a b c => ?_⟩, fun μ k hμ hk x hx => ?_,
    fe (p, r) * (fv p * P), (hP.addVertex p).addEdge p r, fun q hq hqr μ hμ => ?_, fun μ ν hμ h0 hr => ?_⟩
  · cases j with
    | zero =>
      change (X.hang p r).d ((0, S 0), (0, 0)) = _ • ((0, S' 1), (S' 0, 0))
      rw [hd, h1, h2]; simp
    | succ j =>
      change (X.hang p r).d ((0, S (j + 1)), (S j, 0)) = _ • ((0, S' (j + 2)), (S' (j + 1), 0))
      rw [hd, h1, h1, h2]
      refine Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext ?_ (by simp))
      change -((ε * ((j + 1 : ℕ) : K)) • S' (j + 1)) - ε • S' (j + 1) = (-ε * ((j + 1 + 1 : ℕ) : K)) • S' (j + 1)
      push_cast; module
  · cases j with
    | zero =>
      change (X.hang p r).ann r ((0, S 0), (0, 0)) = _ • ((0, S' 0), (0, 0))
      rw [ha, h2]; simp
    | succ j =>
      change (X.hang p r).ann r ((0, S (j + 1)), (S j, 0)) = _ • ((0, S' (j + 1)), (S' j, 0))
      rw [ha, h2, h2]; simp
  · rw [Finset.card_insert_of_notMem hp] at hj
    rcases Nat.lt_or_ge T.card j with h' | h'
    · obtain rfl : j = T.card + 1 := by omega
      exact h3 _ le_rfl (congrArg (fun x => x.2.1) h0)
    · exact h3 j h' (congrArg (fun x => x.1.2) h0)
  · have w1 : S j ∈ X.W (μ - Pi.single p 1) (T.card + 1) := by
      refine h4 j _ (by simp [hpr.symm, a]) (fun t ht => ?_) fun t ht htr => ?_
      · simp [(hT ht).1, b t (by simp [ht])]
      · by_cases htp : t = p
        · subst htp; simp [b t (by simp)]
        · simp [htp, c t (by simp [ht, htp]) htr]
    have w2 : (Nat.casesOn j 0 S : X.M) ∈ X.W (μ - Pi.single p 1 - Pi.single r 1) (T.card + 1) := by
      cases j with
      | zero => exact Submodule.zero_mem _
      | succ j =>
        refine h4 j _ (by simp [hpr.symm, a]) (fun t ht => ?_) fun t ht htr => ?_
        · simp [(hT ht).1, (hT ht).2, b t (by simp [ht])]
        · by_cases htp : t = p
          · subst htp; simp [htr, b t (by simp)]
          · simp [htp, htr, c t (by simp [ht, htp]) htr]
    have hc : ((insert p T).card : ℤ) + 1 - 1 = T.card + 1 := by rw [Finset.card_insert_of_notMem hp]; push_cast; ring
    refine ⟨⟨Submodule.zero_mem _, ?_⟩, ⟨?_, Submodule.zero_mem _⟩⟩
    · rw [hc]; exact w1
    · rw [hc]; exact w2
  · obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := x
    obtain ⟨⟨ma, mb⟩, ⟨mc, me⟩⟩ := hx
    have h1 : μ p = 1 := hμ p (by simp)
    rw [Finset.card_insert_of_notMem hp] at hk
    push_cast at hk
    have hb : b = 0 := h.top _ _ (fun t ht => by simp [(hT ht).1, hμ t (by simp [ht])]) (by omega) _ mb
    have hc : c = 0 := h.top _ _ (fun t ht => by simp [(hT ht).1, (hT ht).2, hμ t (by simp [ht])]) (by omega) _ mc
    exact Prod.ext (Prod.ext (hf.W0 ma (by simp [h1])) hb) (Prod.ext hc (hf.W0 me (by simp [h1, hpr])))
  · have hqp : q ≠ p := fun e => hq (by simp [e])
    have hz := fun ν (h : ν q = μ q) => by_contra fun h' : ¬ (P.coeff ν = 0 ∨ μ q = 0) =>
      (not_or.1 h').2 (h ▸ h5 q (fun h => hq (by simp [h])) hqr ν (not_or.1 h').1)
    by_contra h0
    refine hμ ?_
    rw [coeff_fe_mul, coeff_fv_mul, coeff_fv_mul, (hz μ rfl).resolve_right h0,
      (hz (μ - Pi.single p 1) (by simp [hqp])).resolve_right h0,
      (hz (μ - (Pi.single p 1 + Pi.single r 1)) (by simp [hqp, hqr])).resolve_right h0,
      (hz (μ - (Pi.single p 1 + Pi.single r 1) - Pi.single p 1) (by simp [hqp, hqr])).resolve_right h0]
    simp
  · have hz : ∀ ν : V → ℤ, ν p ≠ 0 → P.coeff ν = 0 := fun ν h' => by_contra fun h'' => h' (h5 p hp hpr ν h'')
    have key : ∀ μ : V → ℤ, μ p = 1 → (fe (p, r) * (fv p * P)).coeff μ =
        -(P.coeff (μ - Pi.single p 1) + P.coeff (μ - Pi.single p 1 - Pi.single r 1)) := by
      intro μ h1
      rw [coeff_fe_mul, coeff_fv_mul, coeff_fv_mul, hz μ (by simp [h1]),
        hz (μ - (Pi.single p 1 + Pi.single r 1) - Pi.single p 1) (by simp [h1, hpr]), ← sub_sub]
      ring
    have hp1 := hμ p (by simp)
    rw [Finset.card_insert_of_notMem hp] at hr
    push_cast at hr
    have gen : ∀ μ ν : V → ℤ, (∀ t ∈ insert p T, μ t = 1 ∧ ν t = 1) → (∀ t ∉ insert p T, t ≠ r → μ t = 0 ∧ ν t = 0) →
        μ r + ν r = T.card + 1 + 1 → P.coeff (μ - Pi.single p 1) + P.coeff (ν - Pi.single p 1 - Pi.single r 1) = 0 := by
      intro μ ν hμ h0 hr
      refine h6 _ _ (fun t ht => ?_) (fun t ht htr => ?_) ?_
      · have := hμ t (by simp [ht]); simp [(hT ht).1, (hT ht).2, this]
      · by_cases htp : t = p
        · subst htp; have := hμ t (by simp); simp [htr, this]
        · have := h0 t (by simp [ht, htp]) htr; simp [htp, htr, this]
      · simp [hpr.symm]; omega
    rw [key μ hp1.1, key ν hp1.2]
    linarith [gen μ ν hμ h0 hr, gen ν μ (fun t ht => (hμ t ht).symm) (fun t ht htr => (h0 t ht htr).symm) (by omega)]

variable {G : SimpleGraph V}

theorem starData [Fintype V] [Fintype G.edgeSet] : ∀ T : Finset V, r ∉ T → (∀ t ∈ T, G.Adj t r) →
    (∀ s ∈ T, ∀ t ∈ T, ¬ G.Adj s t) → StarData (gcx K G (insert r T)) r T := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ _ _
    have h := gcx_isolated (K := K) (G := G) (p := r) (A := {r}) (by simp) (by simp)
    refine starData_pt.of_eqv (h.trans ?_)
    rw [Finset.erase_singleton]
    exact gcx_empty.addVertex r
  | insert p T hp ih =>
    intro hr ha hn
    have hpr : p ≠ r := fun e => hr (by simp [e])
    have he : (insert r (insert p T)).erase p = insert r T := by
      rw [Finset.insert_comm, Finset.erase_insert (by simp [hpr, hp])]
    have h := gcx_leaf (K := K) (G := G) (p := p) (r := r) (A := insert r (insert p T)) (by simp) (by simp) (ha p (by simp))
      fun x hx hpx => by
        rcases Finset.mem_insert.1 hx with h | h
        · exact h
        · exact (hn p (by simp) x h hpx).elim
    rw [he] at h
    exact ((ih (fun h => hr (by simp [h])) (fun t ht => ha t (by simp [ht]))
      fun s hs t ht => hn s (by simp [hs]) t (by simp [ht])).hang (gcx_free (by simp [hpr, hp]))
      (fun h => hr (by simp [h])) hpr hp).of_eqv h

end Cx

/-- **Stars in positive characteristic.** If the characteristic of `K` is `p > 0`, the star with `2 p` vertices, that is,
with `2 p - 1` leaves, is not granular. -/
theorem not_isGranular_star [Fintype V] {p : ℕ} [CharP K p] (r : V) (h : Fintype.card V = 2 * p)
    [Fintype (starGraph r).edgeSet] : ¬ IsGranular K (starGraph r) := by
  intro hG
  have hp : 0 < p := by have := Fintype.card_pos_iff.2 ⟨r⟩; omega
  have hc : (Finset.univ.erase r).card = 2 * p - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, h]
  have D := Cx.starData (K := K) (G := starGraph r) (r := r) (Finset.univ.erase r) (by simp)
    (fun t ht => by simpa using ht) (fun s hs t ht => by simp at hs ht ⊢; tauto)
  rw [Finset.insert_erase (Finset.mem_univ r)] at D
  let μ : V → ℤ := fun t => if t = r then p else 1
  have m1 : ∀ t ∈ Finset.univ.erase r, μ t = 1 := fun t ht => by
    simp only [μ]; exact ite_eq_right (Finset.ne_of_mem_erase ht)
  have m0 : μ r = p := by simp [μ]
  obtain ⟨S, S', ε, h1, -, h3, h4⟩ := D.seq
  obtain ⟨P, hP, -, h6⟩ := D.chi
  have h0 : P.coeff μ = 0 := by
    have := h6 μ μ (fun t ht => ⟨m1 t ht, m1 t ht⟩) (fun t ht htr => (ht (by simp [htr])).elim) (by rw [m0, hc]; omega)
    omega
  obtain ⟨⟨B, hB⟩, hd, hW⟩ := GraphLie.graded (K := K) hP
  have := B.finite
  obtain ⟨κ, hκ⟩ := hG μ
  have z : ∀ k, finrank K (HomologyAt GraphLie.d (GraphLie.piece K (starGraph r)) μ k) = 0 := by
    intro k
    by_cases hk : k = κ
    · have e := B.euler hd hW fun k hk => finrank_homologyAt_eq_zero (hκ k hk)
      rw [hB, h0, abs_zero] at e
      rw [hk]; exact_mod_cast e
    · exact finrank_homologyAt_eq_zero (hκ k hk)
  have ex := (gcx_exact_iff μ _).2 (exists_of_finrank_eq_zero (z ((Finset.univ.erase r).card + 1)))
  obtain ⟨y, hy, e⟩ := ex (S (p - 1)) (h4 _ μ (by rw [m0]; omega) m1 fun t ht htr => (ht (by simp [htr])).elim) (by
    rw [h1, show p - 1 + 1 = p by omega, CharP.cast_eq_zero, mul_zero, zero_smul])
  rw [D.top μ _ m1 (by omega) y hy, map_zero] at e
  exact h3 _ (by omega) e.symm

end Granular
