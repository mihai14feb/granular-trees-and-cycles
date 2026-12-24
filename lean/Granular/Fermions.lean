import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Fermions on a finite chain and the periodic Nicolai model

This file contains the definitions for the physical form of the result on cycles. It does not depend on the rest of the project.

* `Fock s` is the state space of spinless fermions on `s` sites. It has the orthonormal basis of the sets of occupied sites.
* `c j` is the annihilation operator of the site `j`, with the usual sign given by the occupied sites before `j`. Its adjoint `cd j`
  is the creation operator. `c_anticomm`, `cd_anticomm` and `c_cd_anticomm` are the canonical anticommutation relations.
* `supercharge m` and `hamiltonian m` are the periodic Nicolai model on `2 * m` sites.
* `sector k` is the space of the states with exactly `k` fermions, see also `mem_sector_iff`.
-/

namespace Granular.Fermi
open Module Finset
open scoped InnerProductSpace

variable {s : ℕ}

/-- The states of spinless fermions on `s` sites. -/
abbrev Fock (s : ℕ) : Type := EuclideanSpace ℂ (Finset (Fin s))

/-- The sign given by the number of occupied sites before `j`. -/
def sgn (j : Fin s) (S : Finset (Fin s)) : ℂ := (-1) ^ #{i ∈ S | i < j}

/-- The annihilation operator of the site `j`. -/
noncomputable def c (j : Fin s) : Fock s →ₗ[ℂ] Fock s where
  toFun ψ := WithLp.toLp 2 fun S => if j ∈ S then 0 else sgn j S * ψ (insert j S)
  map_add' ψ φ := by ext S; by_cases h : j ∈ S <;> simp [h, mul_add]
  map_smul' a ψ := by ext S; by_cases h : j ∈ S <;> simp [h, mul_left_comm]

/-- The creation operator of the site `j`, the adjoint of `c j`. -/
noncomputable def cd (j : Fin s) : Fock s →ₗ[ℂ] Fock s := LinearMap.adjoint (c j)

/-- The states with exactly `k` fermions. -/
def sector (k : ℤ) : Submodule ℂ (Fock s) where
  carrier := {ψ | ∀ S, (#S : ℤ) ≠ k → ψ S = 0}
  zero_mem' S _ := rfl
  add_mem' {ψ φ} h h' S hS := by simp [h S hS, h' S hS]
  smul_mem' a ψ h S hS := by simp [h S hS]

/-- The site `2 i + 2`, where `2 m` is the site `0`. -/
def next {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨(2 * i + 2) % (2 * m), Nat.mod_lt _ (by have := i.isLt; omega)⟩

/-- The supercharge of the periodic Nicolai model on `2 * m` sites. With sites numbered from `0` it is the sum over `i < m` of
annihilation at `2 i`, creation at `2 i + 1` and annihilation at `2 i + 2`, where `2 m` is the site `0`. -/
noncomputable def supercharge (m : ℕ) : Fock (2 * m) →ₗ[ℂ] Fock (2 * m) :=
  ∑ i : Fin m, c ⟨2 * i, by omega⟩ ∘ₗ cd ⟨2 * i + 1, by omega⟩ ∘ₗ c (next i)

/-- The Hamiltonian of the periodic Nicolai model on `2 * m` sites. -/
noncomputable def hamiltonian (m : ℕ) : Fock (2 * m) →ₗ[ℂ] Fock (2 * m) :=
  supercharge m ∘ₗ LinearMap.adjoint (supercharge m) + LinearMap.adjoint (supercharge m) ∘ₗ supercharge m

/-! ### Signs -/

theorem sgn_mul_self (j : Fin s) (S : Finset (Fin s)) : sgn j S * sgn j S = 1 := by
  rw [sgn, ← mul_pow]; simp

theorem conj_sgn (j : Fin s) (S : Finset (Fin s)) : (starRingEnd ℂ) (sgn j S) = sgn j S := by simp [sgn]

theorem sgn_insert_self (j : Fin s) (S : Finset (Fin s)) : sgn j (insert j S) = sgn j S := by
  rw [sgn, sgn, filter_insert, ite_eq_right (lt_irrefl j)]

theorem sgn_erase_self (j : Fin s) (S : Finset (Fin s)) : sgn j (S.erase j) = sgn j S := by
  by_cases h : j ∈ S
  · rw [← sgn_insert_self, insert_erase h]
  · rw [erase_eq_of_notMem h]

theorem sgn_insert (i : Fin s) {j : Fin s} {S : Finset (Fin s)} (h : j ∉ S) :
    sgn i (insert j S) = if j < i then -sgn i S else sgn i S := by
  rw [sgn, filter_insert]
  split_ifs with h'
  · rw [card_insert_of_notMem (by simp [h]), pow_succ, sgn]; ring
  · rfl

/-! ### The operators -/

theorem c_apply (j : Fin s) (ψ : Fock s) (S : Finset (Fin s)) : c j ψ S = if j ∈ S then 0 else sgn j S * ψ (insert j S) := rfl

/-- The creation operator, written out. -/
noncomputable def cre (j : Fin s) : Fock s →ₗ[ℂ] Fock s where
  toFun ψ := WithLp.toLp 2 fun S => if j ∈ S then sgn j S * ψ (S.erase j) else 0
  map_add' ψ φ := by ext S; by_cases h : j ∈ S <;> simp [h, mul_add]
  map_smul' a ψ := by ext S; by_cases h : j ∈ S <;> simp [h, mul_left_comm]

theorem cre_apply (j : Fin s) (ψ : Fock s) (S : Finset (Fin s)) : cre j ψ S = if j ∈ S then sgn j S * ψ (S.erase j) else 0 := rfl

theorem cd_eq (j : Fin s) : cd j = cre j := by
  symm
  rw [cd, LinearMap.eq_adjoint_iff]
  intro ψ φ
  simp only [PiLp.inner_apply, RCLike.inner_apply, c_apply, cre_apply]
  rw [← sum_filter_add_sum_filter_not univ (fun S : Finset (Fin s) => j ∈ S),
    ← sum_filter_add_sum_filter_not (s := univ) (p := fun S : Finset (Fin s) => j ∈ S)
      (f := fun S => (if j ∈ S then 0 else sgn j S * φ (insert j S)) * (starRingEnd ℂ) (ψ S))]
  rw [sum_eq_zero (s := {S | j ∉ S}) (by intro S hS; simp [(mem_filter.1 hS).2]),
    sum_eq_zero (s := {S | j ∈ S}) (f := fun S => (if j ∈ S then 0 else sgn j S * φ (insert j S)) * (starRingEnd ℂ) (ψ S))
      (by intro S hS; simp [(mem_filter.1 hS).2]), add_zero, zero_add]
  refine sum_nbij' (fun S => S.erase j) (fun S => insert j S) (by simp) (by simp)
    (fun S hS => insert_erase (mem_filter.1 hS).2) (fun S hS => erase_insert (mem_filter.1 hS).2) fun S hS => ?_
  have h := (mem_filter.1 hS).2
  rw [ite_eq_left h, ite_eq_right (notMem_erase j S), insert_erase h, sgn_erase_self, map_mul, conj_sgn]
  ring

theorem cd_apply (j : Fin s) (ψ : Fock s) (S : Finset (Fin s)) : cd j ψ S = if j ∈ S then sgn j S * ψ (S.erase j) else 0 := by
  rw [cd_eq, cre_apply]

theorem c_anticomm (i j : Fin s) (ψ : Fock s) : c i (c j ψ) = -c j (c i ψ) := by
  ext S
  rw [PiLp.neg_apply, c_apply, c_apply, c_apply, c_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi, hj, mem_insert, hij, hij.symm, or_true, or_false, ite_true, ite_false,
    mul_zero, neg_zero]
  rw [sgn_insert _ hi, sgn_insert _ hj, insert_comm]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring
  · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring

theorem cd_anticomm (i j : Fin s) (ψ : Fock s) : cd i (cd j ψ) = -cd j (cd i ψ) := by
  have h : c j ∘ₗ c i = -(c i ∘ₗ c j) := LinearMap.ext fun ψ => c_anticomm j i ψ
  have := congrArg LinearMap.adjoint h
  rw [map_neg, LinearMap.adjoint_comp, LinearMap.adjoint_comp] at this
  exact LinearMap.congr_fun this ψ

theorem c_cd_anticomm (i j : Fin s) (ψ : Fock s) : c i (cd j ψ) = (if i = j then ψ else 0) - cd j (c i ψ) := by
  ext S
  rw [PiLp.sub_apply, c_apply, cd_apply, cd_apply, c_apply]
  rcases eq_or_ne i j with rfl | hij
  · by_cases hi : i ∈ S
    · simp only [hi, ite_true, notMem_erase, ite_false, insert_erase hi, sgn_erase_self]
      rw [← mul_assoc, sgn_mul_self]; ring
    · simp only [hi, ite_true, ite_false, mem_insert, true_or, erase_insert hi, sgn_insert_self]
      rw [← mul_assoc, sgn_mul_self]; ring
  · rw [ite_eq_right hij]
    by_cases hi : i ∈ S
    · simp [hi, hij]
    by_cases hj : j ∈ S
    · obtain ⟨T, hT, rfl⟩ : ∃ T, j ∉ T ∧ insert j T = S := ⟨S.erase j, notMem_erase j S, insert_erase hj⟩
      have hiT : i ∉ T := fun h => hi (mem_insert_of_mem h)
      have e : (insert i (insert j T)).erase j = insert i T := by
        rw [insert_comm, erase_insert (by simp [hij.symm, hT])]
      simp only [hi, ite_false, mem_insert, true_or, or_true, ite_true, e, erase_insert hT, hiT, sgn_insert_self,
        sgn_insert i hT, sgn_insert j hi, PiLp.zero_apply]
      rcases lt_or_gt_of_ne hij with h | h
      · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring
      · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring
    · simp [hi, hj, hij.symm]

theorem c_mem {j : Fin s} {k : ℤ} {ψ : Fock s} (h : ψ ∈ sector k) : c j ψ ∈ sector (k - 1) := by
  intro S hS
  rw [c_apply]
  split_ifs with hj
  · rfl
  · rw [h _ (by rw [card_insert_of_notMem hj]; push_cast; omega), mul_zero]

theorem cd_mem {j : Fin s} {k : ℤ} {ψ : Fock s} (h : ψ ∈ sector k) : cd j ψ ∈ sector (k + 1) := by
  intro S hS
  rw [cd_apply]
  split_ifs with hj
  · rw [h _ (by have := card_erase_add_one hj; omega), mul_zero]
  · rfl

/-- The number operator multiplies by the number of occupied sites. -/
theorem number_apply (ψ : Fock s) (S : Finset (Fin s)) : (∑ j, cd j (c j ψ)) S = #S * ψ S := by
  have h : ∀ j, (cd j (c j ψ)) S = if j ∈ S then ψ S else 0 := fun j => by
    rw [cd_apply]
    split_ifs with hj
    · rw [c_apply, ite_eq_right (notMem_erase j S), insert_erase hj, sgn_erase_self, ← mul_assoc, sgn_mul_self, one_mul]
    · rfl
  simp [Finset.sum_apply, h]

/-- The states with exactly `k` fermions are the eigenvectors of the number operator with eigenvalue `k`. -/
theorem mem_sector_iff (k : ℤ) (ψ : Fock s) : ψ ∈ sector k ↔ ∑ j, cd j (c j ψ) = (k : ℂ) • ψ := by
  constructor
  · intro h
    ext S
    rw [number_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hS : (#S : ℤ) = k
    · rw [← hS]; push_cast; rfl
    · rw [h S hS, mul_zero, mul_zero]
  · intro h S hS
    have h1 := number_apply ψ S
    rw [h, PiLp.smul_apply, smul_eq_mul] at h1
    have h2 : ((k : ℂ) - #S) * ψ S = 0 := by rw [sub_mul, h1, sub_self]
    refine (mul_eq_zero.1 h2).resolve_left fun h3 => hS ?_
    exact_mod_cast (sub_eq_zero.1 h3).symm

theorem adjoint_supercharge (m : ℕ) : LinearMap.adjoint (supercharge m) =
    ∑ i : Fin m, cd (next i) ∘ₗ c ⟨2 * i + 1, by omega⟩ ∘ₗ cd ⟨2 * i, by omega⟩ := by
  rw [supercharge, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, cd, LinearMap.adjoint_adjoint, LinearMap.comp_assoc]
  rfl

theorem supercharge_mem {m : ℕ} {k : ℤ} {ψ : Fock (2 * m)} (h : ψ ∈ sector k) : supercharge m ψ ∈ sector (k - 1) := by
  rw [supercharge, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  have := c_mem (j := ⟨2 * i, by omega⟩) (cd_mem (j := ⟨2 * i + 1, by omega⟩)
    (c_mem (j := (next i)) h))
  rwa [sub_add_cancel] at this

theorem adjoint_supercharge_mem {m : ℕ} {k : ℤ} {ψ : Fock (2 * m)} (h : ψ ∈ sector k) :
    LinearMap.adjoint (supercharge m) ψ ∈ sector (k + 1) := by
  rw [adjoint_supercharge, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  have := cd_mem (j := (next i)) (c_mem (j := ⟨2 * i + 1, by omega⟩)
    (cd_mem (j := ⟨2 * i, by omega⟩) h))
  rwa [add_sub_cancel_right] at this

/-! ### The Hodge argument -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem ker_laplace (Q : E →ₗ[ℂ] E) (ψ : E) : (Q ∘ₗ LinearMap.adjoint Q + LinearMap.adjoint Q ∘ₗ Q) ψ = 0 ↔
    Q ψ = 0 ∧ LinearMap.adjoint Q ψ = 0 := by
  constructor
  · intro h
    have h1 : ⟪(Q ∘ₗ LinearMap.adjoint Q + LinearMap.adjoint Q ∘ₗ Q) ψ, ψ⟫_ℂ = 0 := by rw [h, inner_zero_left]
    rw [LinearMap.add_apply, inner_add_left, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      ← LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖LinearMap.adjoint Q ψ‖ ^ 2 + ‖Q ψ‖ ^ 2 = 0 := Complex.ofReal_injective (by push_cast; exact h1)
    have h3 := sq_nonneg ‖LinearMap.adjoint Q ψ‖
    have h4 := sq_nonneg ‖Q ψ‖
    exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)),
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))⟩
  · rintro ⟨h1, h2⟩; simp [h1, h2]

/-- The kernel of `Q Q* + Q* Q` has the dimension of the homology of `Q`. -/
theorem finrank_laplace (Q : E →ₗ[ℂ] E) {A B : Submodule ℂ E} (h1 : ∀ ψ ∈ B, Q ψ ∈ A) (h2 : ∀ ψ, Q (Q ψ) = 0)
    (h3 : ∀ ψ ∈ A, LinearMap.adjoint Q ψ ∈ B) :
    finrank ℂ (B.map Q) + finrank ℂ ↥(LinearMap.ker (Q ∘ₗ LinearMap.adjoint Q + LinearMap.adjoint Q ∘ₗ Q) ⊓ A) =
      finrank ℂ ↥(LinearMap.ker Q ⊓ A) := by
  have le : B.map Q ≤ LinearMap.ker Q ⊓ A := by
    rintro _ ⟨ψ, hψ, rfl⟩; exact ⟨h2 ψ, h1 ψ hψ⟩
  have : LinearMap.ker (Q ∘ₗ LinearMap.adjoint Q + LinearMap.adjoint Q ∘ₗ Q) ⊓ A = (B.map Q)ᗮ ⊓ (LinearMap.ker Q ⊓ A) := by
    ext ψ
    rw [Submodule.mem_inf, LinearMap.mem_ker, ker_laplace, Submodule.mem_inf, Submodule.mem_inf, LinearMap.mem_ker,
      Submodule.mem_orthogonal]
    constructor
    · rintro ⟨⟨h, h'⟩, hA⟩
      refine ⟨?_, h, hA⟩
      rintro _ ⟨φ, -, rfl⟩
      rw [← LinearMap.adjoint_inner_right, h', inner_zero_right]
    · rintro ⟨h, h', hA⟩
      refine ⟨⟨h', ?_⟩, hA⟩
      have := h _ ⟨_, h3 ψ hA, rfl⟩
      rwa [← LinearMap.adjoint_inner_right, inner_self_eq_zero] at this
  rw [this, Submodule.finrank_add_inf_finrank_orthogonal le]

end

end Granular.Fermi
