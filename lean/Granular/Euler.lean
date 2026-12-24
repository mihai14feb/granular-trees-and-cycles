import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Dimensions of homology from the Euler characteristic

`M` is a vector space with a differential `d` and submodules `W μ k` (weight `μ`, degree `k`). If every piece has homology in
at most one degree, then the dimension of this homology is the absolute value of the Euler characteristic of the piece, and
the dimension of the total homology is the sum of these absolute values.
-/

namespace Granular
open Module

section
variable {K M A : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The homology of the piece of weight `μ` in degree `k`: cycles modulo boundaries. -/
abbrev HomologyAt (d : M →ₗ[K] M) (W : A → ℤ → Submodule K M) (μ : A) (k : ℤ) : Type _ :=
  ↥(LinearMap.ker d ⊓ W μ k) ⧸ ((W μ (k + 1)).map d).submoduleOf (LinearMap.ker d ⊓ W μ k)

/-- The total homology: cycles modulo boundaries. -/
abbrev TotalHomology (d : M →ₗ[K] M) : Type _ :=
  ↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)

theorem finrank_quot [Module.Finite K M] {p q : Submodule K M} (h : p ≤ q) :
    finrank K (q ⧸ p.submoduleOf q) + finrank K p = finrank K q := by
  rw [← (Submodule.submoduleOfEquivOfLe h).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

theorem rank_nullity [Module.Finite K M] (d : M →ₗ[K] M) (p : Submodule K M) :
    finrank K (p.map d) + finrank K ↥(LinearMap.ker d ⊓ p) = finrank K p := by
  have h := (d.domRestrict p).finrank_range_add_finrank_ker
  have e : LinearMap.ker (d.domRestrict p) = (LinearMap.ker d ⊓ p).submoduleOf p := by
    ext x; simp [Submodule.submoduleOf]
  rwa [LinearMap.range_domRestrict, e, (Submodule.submoduleOfEquivOfLe inf_le_right).finrank_eq] at h

theorem finrank_iSup [Module.Finite K M] {B : Type*} {p : B → Submodule K M} (hp : iSupIndep p) (T : Finset B)
    (hT : ∀ b ∉ T, p b = ⊥) : finrank K ↥(⨆ b, p b) = ∑ᶠ b, finrank K (p b) := by
  classical
  have key : ∀ S : Finset B, finrank K ↥(⨆ b ∈ S, p b) = ∑ b ∈ S, finrank K (p b) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have hd : Disjoint (p a) (⨆ b ∈ S, p b) := (hp a).mono_right <| iSup₂_le fun b hb =>
        le_iSup₂_of_le (f := fun b (_ : b ≠ a) => p b) b (fun e : b = a => ha (e ▸ hb)) le_rfl
      have := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ b ∈ S, p b)
      rw [hd.eq_bot, finrank_bot, add_zero] at this
      rw [Finset.iSup_insert, this, ih, Finset.sum_insert ha]
  have e : ⨆ b, p b = ⨆ b ∈ T, p b := by
    refine le_antisymm (iSup_le fun b => ?_) (iSup₂_le fun b _ => le_iSup p b)
    by_cases hb : b ∈ T
    · exact le_iSup₂_of_le b hb le_rfl
    · rw [hT b hb]; exact bot_le
  rw [e, key, finsum_eq_sum_of_support_subset]
  intro b hb
  by_contra h
  exact hb (by simp [hT b h])

/-- A finite basis of homogeneous elements: the basis element `j` has weight `w j` and degree `g j`. -/
structure GB (W : A → ℤ → Submodule K M) where
  ι : Type
  [ft : Fintype ι]
  b : Basis ι K M
  w : ι → A
  g : ι → ℤ
  mem : ∀ μ k x, x ∈ W μ k ↔ ∀ j, b.repr x j ≠ 0 → w j = μ ∧ g j = k

attribute [instance] GB.ft

namespace GB
variable {W : A → ℤ → Submodule K M} (B : GB W)
include B

theorem finite : Module.Finite K M := Module.Finite.of_basis B.b

theorem eq_span (μ : A) (k : ℤ) : W μ k = Submodule.span K (B.b '' {j | B.w j = μ ∧ B.g j = k}) := by
  ext x
  rw [B.mem, Basis.mem_span_image]
  exact ⟨fun h j hj => h j (by simpa using hj), fun h j hj => h (by simpa using hj)⟩

open Classical in
theorem finrank_W (μ : A) (k : ℤ) : finrank K (W μ k) = ∑ j, if B.w j = μ ∧ B.g j = k then 1 else 0 := by
  have h := finrank_span_eq_card (R := K)
    (B.b.linearIndependent.comp (Subtype.val : {j // B.w j = μ ∧ B.g j = k} → B.ι) Subtype.val_injective)
  rw [Set.range_comp, Subtype.range_coe_subtype, ← B.eq_span] at h
  rw [h, Fintype.card_subtype, Finset.card_filter]

theorem bot {μ : A} {k : ℤ} (h : ∀ j, ¬ (B.w j = μ ∧ B.g j = k)) : W μ k = ⊥ := by
  rw [B.eq_span, show {j | B.w j = μ ∧ B.g j = k} = ∅ from Set.eq_empty_iff_forall_notMem.2 h]; simp

theorem indep : iSupIndep fun a : A × ℤ => W a.1 a.2 := by
  intro a
  have h : ⨆ c, ⨆ _ : c ≠ a, W c.1 c.2 ≤ Submodule.span K (B.b '' {j | ¬ (B.w j = a.1 ∧ B.g j = a.2)}) := by
    refine iSup₂_le fun c hc => ?_
    rw [B.eq_span]
    refine Submodule.span_mono (Set.image_mono ?_)
    rintro j ⟨h1, h2⟩ ⟨h3, h4⟩
    exact hc (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  refine Disjoint.mono_right h ?_
  dsimp only
  rw [B.eq_span]
  exact B.b.linearIndependent.disjoint_span_image (Set.disjoint_left.2 fun j h h' => h' h)

theorem iSup_eq : ⨆ a : A × ℤ, W a.1 a.2 = ⊤ := by
  rw [eq_top_iff, ← B.b.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine Submodule.mem_iSup_of_mem (B.w j, B.g j) ((B.mem _ _ _).2 fun i hi => ?_)
  classical
  rw [Basis.repr_self, Finsupp.single_apply] at hi
  obtain rfl : j = i := by by_contra h; simp [h] at hi
  exact ⟨rfl, rfl⟩

open Classical in
/-- The Euler characteristic of the piece of weight `μ`. -/
noncomputable def chi (μ : A) : ℤ := ∑ j, if B.w j = μ then ((B.g j).negOnePow : ℤ) else 0

theorem chi_eq (μ : A) : B.chi μ = ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * finrank K (W μ k) := by
  classical
  have h : ∀ k : ℤ, (k.negOnePow : ℤ) * finrank K (W μ k) =
      ∑ j, if B.w j = μ ∧ B.g j = k then (k.negOnePow : ℤ) else 0 := by
    intro k; rw [B.finrank_W, Nat.cast_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  simp only [h]
  rw [finsum_sum_comm, chi]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [finsum_eq_single _ (B.g j) fun k hk => ite_eq_right fun h => hk h.2.symm]
    simp
  · intro j _
    refine (Set.finite_singleton (B.g j)).subset fun k hk => ?_
    by_contra h
    exact hk (ite_eq_right fun h' => h h'.2.symm)

theorem supp_finite : {a : A × ℤ | W a.1 a.2 ≠ ⊥}.Finite := by
  refine (Set.finite_range fun j => (B.w j, B.g j)).subset fun a ha => ?_
  by_contra h
  exact ha (B.bot fun j hj => h ⟨j, Prod.ext hj.1 hj.2⟩)

variable {d : M →ₗ[K] M}

theorem betti_add (hd : ∀ x, d (d x) = 0) (hW : ∀ μ k x, x ∈ W μ k → d x ∈ W μ (k - 1)) (μ : A) (k : ℤ) :
    finrank K (HomologyAt d W μ k) + finrank K ((W μ (k + 1)).map d) + finrank K ((W μ k).map d) = finrank K (W μ k) := by
  have := B.finite
  have h : (W μ (k + 1)).map d ≤ LinearMap.ker d ⊓ W μ k := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hd x, by simpa using hW _ _ _ hx⟩
  rw [finrank_quot h, add_comm, rank_nullity]

theorem euler (hd : ∀ x, d (d x) = 0) (hW : ∀ μ k x, x ∈ W μ k → d x ∈ W μ (k - 1)) {μ : A} {κ : ℤ}
    (h : ∀ k ≠ κ, finrank K (HomologyAt d W μ k) = 0) : (finrank K (HomologyAt d W μ κ) : ℤ) = |B.chi μ| := by
  have fin : ∀ f : ℤ → ℕ, (∀ k, W μ k = ⊥ → f k = 0) → (Function.support fun k : ℤ => (k.negOnePow : ℤ) * f k).Finite := by
    intro f hf
    refine (B.supp_finite.image Prod.snd).subset fun k hk => ⟨(μ, k), fun h => hk ?_, rfl⟩
    simp [hf k h]
  set r : ℤ → ℕ := fun k => finrank K ((W μ k).map d) with hr
  have r0 : ∀ k, W μ k = ⊥ → r k = 0 := fun k hk => by
    simp only [hr]; rw [hk, Submodule.map_bot, finrank_bot]
  have e : ∀ k : ℤ, (k.negOnePow : ℤ) * finrank K (W μ k) =
      (k.negOnePow : ℤ) * finrank K (HomologyAt d W μ k) + (-(((k + 1).negOnePow : ℤ) * r (k + 1)) + (k.negOnePow : ℤ) * r k) := by
    intro k
    rw [← B.betti_add hd hW μ k, Int.negOnePow_succ]; push_cast; ring
  have f1 : (Function.support fun k : ℤ => ((k + 1).negOnePow : ℤ) * r (k + 1)).Finite :=
    (fin r r0).preimage (f := fun k : ℤ => k + 1) (add_left_injective 1).injOn
  have f2 : (Function.support fun k : ℤ => (k.negOnePow : ℤ) * finrank K (HomologyAt d W μ k)).Finite :=
    (Set.finite_singleton κ).subset fun k hk => by
      by_contra hne; exact hk (by simp [h k hne])
  have t : ∑ᶠ k : ℤ, ((k + 1).negOnePow : ℤ) * r (k + 1) = ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * r k :=
    finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun k : ℤ => (k.negOnePow : ℤ) * r k)
  rw [B.chi_eq]
  simp only [e]
  rw [finsum_add_distrib f2 (((fin r r0).union f1).subset ?_), finsum_add_distrib ?_ (fin r r0), finsum_neg_distrib, t,
    neg_add_cancel, add_zero, finsum_eq_single _ κ fun k hk => by simp [h k hk], abs_mul, Int.abs_negOnePow, one_mul, Nat.abs_cast]
  · refine f1.subset fun k hk h' => hk ?_
    simp only [h', neg_zero]
  · intro k hk
    by_contra hne
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hne
    exact hk (by simp only [hne.1, hne.2]; rfl)

/-- If every piece has homology in at most one degree, the dimension of the total homology is the sum of the absolute values
of the Euler characteristics. -/
theorem total (hd : ∀ x, d (d x) = 0) (hW : ∀ μ k x, x ∈ W μ k → d x ∈ W μ (k - 1))
    (h : ∀ μ, ∃ κ, ∀ k ≠ κ, finrank K (HomologyAt d W μ k) = 0) :
    (finrank K (TotalHomology d) : ℤ) = ∑ᶠ μ, |B.chi μ| := by
  have := B.finite
  have s1 : finrank K (TotalHomology d) + finrank K (LinearMap.range d) = finrank K (LinearMap.ker d) :=
    finrank_quot (by rintro _ ⟨x, rfl⟩; exact hd x)
  have s2 := d.finrank_range_add_finrank_ker
  have fin : ∀ f : A × ℤ → ℕ, (∀ a, W a.1 a.2 = ⊥ → f a = 0) → (Function.support f).Finite := fun f hf =>
    B.supp_finite.subset fun a ha h => ha (hf a h)
  have m : finrank K M = ∑ᶠ a : A × ℤ, finrank K (W a.1 a.2) := by
    rw [← finrank_iSup B.indep B.supp_finite.toFinset (fun a ha => by simpa using ha), B.iSup_eq, finrank_top]
  have rg : finrank K (LinearMap.range d) = ∑ᶠ a : A × ℤ, finrank K ((W a.1 a.2).map d) := by
    rw [← finrank_iSup (p := fun a : A × ℤ => (W a.1 a.2).map d) ?_ B.supp_finite.toFinset ?_, ← Submodule.map_iSup, B.iSup_eq,
      Submodule.map_top]
    · refine iSupIndep.mono (B.indep.comp (f := fun a : A × ℤ => (a.1, a.2 - 1)) ?_) ?_
      · rintro ⟨a, k⟩ ⟨b, l⟩ e
        simp only [Prod.mk.injEq] at e
        exact Prod.ext e.1 (by simpa using e.2)
      · rintro ⟨a, k⟩ _ ⟨x, hx, rfl⟩
        exact hW _ _ _ hx
    · intro a ha
      have : W a.1 a.2 = ⊥ := by simpa using ha
      simp [this]
  have sh : ∑ᶠ a : A × ℤ, finrank K ((W a.1 (a.2 + 1)).map d) = ∑ᶠ a : A × ℤ, finrank K ((W a.1 a.2).map d) :=
    finsum_comp_equiv (Equiv.prodCongr (Equiv.refl A) (Equiv.addRight (1 : ℤ)))
      (f := fun a : A × ℤ => finrank K ((W a.1 a.2).map d))
  have f1 : (Function.support fun a : A × ℤ => finrank K ((W a.1 a.2).map d)).Finite := fin _ fun a ha => by simp [ha]
  have f3 : (Function.support fun a : A × ℤ => finrank K ((W a.1 (a.2 + 1)).map d)).Finite :=
    f1.preimage (f := fun a : A × ℤ => (a.1, a.2 + 1)) (by
      rintro ⟨a, k⟩ _ ⟨b, l⟩ _ e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext e.1 (by simpa using e.2))
  have f2 : (Function.support fun a : A × ℤ => finrank K (HomologyAt d W a.1 a.2)).Finite := fin _ fun a ha => by
    have h1 := B.betti_add hd hW a.1 a.2
    have h2 : finrank K (W a.1 a.2) = 0 := by rw [ha, finrank_bot]
    omega
  have e : ∑ᶠ a : A × ℤ, finrank K (W a.1 a.2) = ∑ᶠ a : A × ℤ, finrank K (HomologyAt d W a.1 a.2) +
      ∑ᶠ a : A × ℤ, finrank K ((W a.1 (a.2 + 1)).map d) + ∑ᶠ a : A × ℤ, finrank K ((W a.1 a.2).map d) := by
    rw [← finsum_add_distrib f2 f3, ← finsum_add_distrib ((f2.union f3).subset (Function.support_add _ _)) f1]
    exact finsum_congr fun a => (B.betti_add hd hW a.1 a.2).symm
  have t : finrank K (TotalHomology d) = ∑ᶠ a : A × ℤ, finrank K (HomologyAt d W a.1 a.2) := by
    rw [sh] at e; omega
  have c : ∀ μ, ((∑ᶠ k : ℤ, finrank K (HomologyAt d W μ k) : ℕ) : ℤ) = |B.chi μ| := by
    intro μ
    obtain ⟨κ, hκ⟩ := h μ
    rw [finsum_eq_single _ κ hκ, B.euler hd hW hκ]
  rw [t, finsum_curry _ f2]
  simp only [← c]
  refine map_finsum (Nat.castAddMonoidHom ℤ) ((f2.image Prod.fst).subset fun μ hμ => ?_)
  by_contra hne
  exact hμ ((finsum_congr fun k => by_contra fun hk => hne ⟨(μ, k), hk, rfl⟩).trans finsum_zero)

omit B in
/-- The part of degree `k`, for all weights together. -/
abbrev deg (W : A → ℤ → Submodule K M) (_ : Unit) (k : ℤ) : Submodule K M := ⨆ μ, W μ k

/-- The same basis without the weights. -/
noncomputable def forget : GB (deg W) where
  ι := B.ι
  b := B.b
  w _ := ()
  g := B.g
  mem _ k x := by
    have h : ⨆ μ, W μ k = Submodule.span K (B.b '' {j | B.g j = k}) := by
      simp only [B.eq_span, ← Submodule.span_iUnion, ← Set.image_iUnion]
      congr 2; ext j; simp
    rw [deg, h, Basis.mem_span_image]
    exact ⟨fun h j hj => ⟨rfl, h (by simpa using hj)⟩, fun h j hj => (h j (by simpa using hj)).2⟩

/-- The dimension of the homology in degree `k` is the sum over all weights. -/
theorem finrank_deg (hd : ∀ x, d (d x) = 0) (hW : ∀ μ k x, x ∈ W μ k → d x ∈ W μ (k - 1)) (k : ℤ) :
    finrank K (HomologyAt d (deg W) () k) = ∑ᶠ μ, finrank K (HomologyAt d W μ k) := by
  have := B.finite
  have hd' : ∀ (u : Unit) k x, x ∈ deg W u k → d x ∈ deg W u (k - 1) := by
    intro _ k x hx
    induction hx using Submodule.iSup_induction' with
    | mem μ x hx => exact Submodule.mem_iSup_of_mem μ (hW μ k x hx)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have fin : ∀ l : ℤ, {μ | W μ l ≠ ⊥}.Finite := fun l =>
    (B.supp_finite.image Prod.fst).subset fun μ hμ => ⟨(μ, l), hμ, rfl⟩
  have ind : ∀ l : ℤ, iSupIndep fun μ => W μ l := fun l =>
    B.indep.comp (f := fun μ => (μ, l)) fun _ _ e => (Prod.ext_iff.1 e).1
  have a1 : finrank K (deg W () k) = ∑ᶠ μ, finrank K (W μ k) :=
    finrank_iSup (ind k) (fin k).toFinset fun μ hμ => by simpa using hμ
  have a2 : ∀ l, finrank K ((deg W () l).map d) = ∑ᶠ μ, finrank K ((W μ l).map d) := by
    intro l
    rw [deg, Submodule.map_iSup]
    refine finrank_iSup ((ind (l - 1)).mono fun μ => ?_) (fin l).toFinset fun μ hμ => ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hW _ _ _ hx
    · have : W μ l = ⊥ := by simpa using hμ
      rw [this, Submodule.map_bot]
  have s : ∀ (f : A → ℕ) (l : ℤ), (∀ μ, W μ l = ⊥ → f μ = 0) → (Function.support f).Finite := fun f l hf =>
    (fin l).subset fun μ hμ h => hμ (hf μ h)
  have h := B.forget.betti_add hd hd' () k
  rw [a1, a2, a2] at h
  have e : ∑ᶠ μ, finrank K (W μ k) = ∑ᶠ μ, finrank K (HomologyAt d W μ k) + ∑ᶠ μ, finrank K ((W μ (k + 1)).map d) +
      ∑ᶠ μ, finrank K ((W μ k).map d) := by
    have z : ∀ μ, W μ k = ⊥ → finrank K (HomologyAt d W μ k) = 0 := fun μ hμ => by
      have h1 := B.betti_add hd hW μ k
      have h2 : finrank K (W μ k) = 0 := by rw [hμ, finrank_bot]
      omega
    have f1 := s _ k z
    have f2 := s (fun μ => finrank K ((W μ (k + 1)).map d)) (k + 1) fun μ hμ => by simp [hμ]
    have f3 := s (fun μ => finrank K ((W μ k).map d)) k fun μ hμ => by simp [hμ]
    rw [← finsum_add_distrib f1 f2, ← finsum_add_distrib ((f1.union f2).subset (Function.support_add _ _)) f3]
    exact finsum_congr fun μ => (B.betti_add hd hW μ k).symm
  omega

/-- A graded basis can be moved along an isomorphism. -/
noncomputable def transfer {N : Type*} [AddCommGroup N] [Module K N] {W' : A → ℤ → Submodule K N} (e : M ≃ₗ[K] N)
    (h : ∀ μ k m, e m ∈ W' μ k ↔ m ∈ W μ k) : GB W' where
  ι := B.ι
  b := B.b.map e
  w := B.w
  g := B.g
  mem μ k x := by
    obtain ⟨m, rfl⟩ := e.surjective x
    rw [h, B.mem]; simp

theorem transfer_chi {N : Type*} [AddCommGroup N] [Module K N] {W' : A → ℤ → Submodule K N} (e : M ≃ₗ[K] N)
    (h : ∀ μ k m, e m ∈ W' μ k ↔ m ∈ W μ k) (μ : A) : (B.transfer e h).chi μ = B.chi μ := rfl

variable [AddCommGroup A]

/-- The graded basis after a new letter of weight `a` and degree one has been adjoined. -/
noncomputable def shift (a : A) : GB fun μ k => (W μ k).prod (W (μ - a) (k - 1)) where
  ι := B.ι ⊕ B.ι
  b := B.b.prod B.b
  w := Sum.elim B.w fun j => B.w j + a
  g := Sum.elim B.g fun j => B.g j + 1
  mem μ k := by
    rintro ⟨m, n⟩
    rw [Submodule.mem_prod, B.mem, B.mem, Sum.forall]
    simp only [Basis.prod_repr_inl, Basis.prod_repr_inr, Sum.elim_inl, Sum.elim_inr, eq_sub_iff_add_eq]

theorem shift_chi (a μ : A) : (B.shift a).chi μ = B.chi μ - B.chi (μ - a) := by
  classical
  have h : (B.shift a).chi μ = ∑ j : B.ι ⊕ B.ι, if Sum.elim B.w (fun j => B.w j + a) j = μ then
      ((Sum.elim B.g (fun j => B.g j + 1) j).negOnePow : ℤ) else 0 := by
    unfold chi; exact Finset.sum_congr rfl fun _ _ => by congr
  rw [h, Fintype.sum_sum_type, chi, chi, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, eq_sub_iff_add_eq, Int.negOnePow_succ]
  split_ifs <;> simp

end GB

theorem finrank_homologyAt_eq_zero {d : M →ₗ[K] M} {W : A → ℤ → Submodule K M} {μ : A} {k : ℤ}
    (h : ∀ z ∈ W μ k, d z = 0 → ∃ y ∈ W μ (k + 1), d y = z) : finrank K (HomologyAt d W μ k) = 0 := by
  have : Subsingleton (HomologyAt d W μ k) := by
    refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 ?_)
    rintro ⟨z, hz, hz'⟩ -
    obtain ⟨y, hy, e⟩ := h z hz' hz
    exact ⟨y, hy, e⟩
  exact finrank_zero_of_subsingleton

end
end Granular
