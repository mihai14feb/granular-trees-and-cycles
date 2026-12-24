import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Lie.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Graph Lie algebras and their Chevalley–Eilenberg complex

This file contains the definitions that appear in the final statements. It does not depend on the rest of the project.

* `GraphLie K G` is the two-step nilpotent Lie algebra of the graph `G`: a basis is given by the vertices and the edges
  of `G`, the bracket of the two ends of an edge is that edge (up to a sign, fixed by an orientation), and all other
  brackets of basis elements vanish.
* `GraphLie.d` is the Chevalley–Eilenberg differential on the exterior algebra. `GraphLie.d_formula` is the usual
  formula for it.
* `GraphLie.piece μ k` is the part of weight `μ` and degree `k`.
* `IsGranular K G` says that for every weight the homology is nonzero in at most one degree.
-/

namespace Granular
universe u v
variable (K : Type u) {V : Type v} [Field K] (G : SimpleGraph V)

/-- The Lie algebra of a graph. -/
def GraphLie : Type (max u v) := (V ⊕ G.edgeSet) →₀ K

namespace GraphLie

noncomputable instance : AddCommGroup (GraphLie K G) := inferInstanceAs (AddCommGroup ((V ⊕ G.edgeSet) →₀ K))
noncomputable instance : Module K (GraphLie K G) := inferInstanceAs (Module K ((V ⊕ G.edgeSet) →₀ K))

variable {G}

/-- The basis element of a vertex or an edge. -/
noncomputable def basis (g : V ⊕ G.edgeSet) : GraphLie K G := Finsupp.single g 1

variable {K}

/-- The coordinate of a vertex or an edge. -/
noncomputable def coord (g : V ⊕ G.edgeSet) : GraphLie K G →ₗ[K] K := Finsupp.lapply g

/-- The ends of an edge, in some order. -/
noncomputable def ends (e : G.edgeSet) : V × V := Quot.out e.1

theorem ends_spec (e : G.edgeSet) : s((ends e).1, (ends e).2) = e.1 := Quot.out_eq e.1

theorem ends_ne (e : G.edgeSet) : (ends e).1 ≠ (ends e).2 := by
  have h : s((ends e).1, (ends e).2) ∈ G.edgeSet := by rw [ends_spec]; exact e.2
  exact G.ne_of_adj h

theorem coord_basis [DecidableEq (V ⊕ G.edgeSet)] (g h : V ⊕ G.edgeSet) :
    coord g (basis K h) = if h = g then 1 else 0 := by
  classical
  change (Finsupp.single h (1 : K)) g = _
  rw [Finsupp.single_apply]

theorem coord_basis_self (g : V ⊕ G.edgeSet) : coord g (basis K g) = 1 := by classical simp [coord_basis]
theorem coord_basis_ne {g h : V ⊕ G.edgeSet} (hgh : h ≠ g) : coord g (basis K h) = 0 := by
  classical simp [coord_basis, hgh]

variable [Fintype G.edgeSet]

/-- The coefficient of the edge `e` in the bracket. -/
noncomputable def coeff (e : G.edgeSet) (a b : GraphLie K G) : K :=
  coord (.inl (ends e).2) a * coord (.inl (ends e).1) b - coord (.inl (ends e).1) a * coord (.inl (ends e).2) b

noncomputable instance : Bracket (GraphLie K G) (GraphLie K G) := ⟨fun a b => ∑ e, coeff e a b • basis K (.inr e)⟩

theorem lie_def (a b : GraphLie K G) : ⁅a, b⁆ = ∑ e, coeff e a b • basis K (.inr e) := rfl

theorem coord_lie (v : V) (a b : GraphLie K G) : coord (.inl v) ⁅a, b⁆ = 0 := by
  rw [lie_def, map_sum]
  exact Finset.sum_eq_zero fun e _ => by rw [map_smul, coord_basis_ne (by simp), smul_zero]

theorem lie_lie_zero (a b c : GraphLie K G) : ⁅a, ⁅b, c⁆⁆ = 0 := by
  rw [lie_def]
  exact Finset.sum_eq_zero fun e _ => by simp [coeff, coord_lie]

theorem lie_lie_zero' (a b c : GraphLie K G) : ⁅⁅a, b⁆, c⁆ = 0 := by
  rw [lie_def]
  exact Finset.sum_eq_zero fun e _ => by simp [coeff, coord_lie]

noncomputable instance : LieRing (GraphLie K G) where
  add_lie a b c := by
    simp only [lie_def, ← Finset.sum_add_distrib, ← add_smul]
    exact Finset.sum_congr rfl fun e _ => by congr 1; simp [coeff]; ring
  lie_add a b c := by
    simp only [lie_def, ← Finset.sum_add_distrib, ← add_smul]
    exact Finset.sum_congr rfl fun e _ => by congr 1; simp [coeff]; ring
  lie_self a := by
    rw [lie_def]
    exact Finset.sum_eq_zero fun e _ => by rw [coeff, mul_comm, sub_self, zero_smul]
  leibniz_lie a b c := by rw [lie_lie_zero, lie_lie_zero', lie_lie_zero, add_zero]

noncomputable instance : LieAlgebra K (GraphLie K G) where
  lie_smul c a b := by
    simp only [lie_def, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun e _ => by congr 1; simp [coeff]; ring

/-- The bracket of the two ends of an edge. -/
theorem lie_ends (e : G.edgeSet) :
    ⁅(basis K (.inl (ends e).2) : GraphLie K G), (basis K (.inl (ends e).1) : GraphLie K G)⁆ = basis K (.inr e) := by
  classical
  rw [lie_def, Finset.sum_eq_single e]
  · have h1 := ends_ne e
    simp [coeff, coord_basis, h1, h1.symm]
  · intro f _ hf
    rw [coeff, coord_basis, coord_basis, coord_basis, coord_basis]
    have key : ¬ ((ends e).2 = (ends f).2 ∧ (ends e).1 = (ends f).1) := fun h => hf (Subtype.ext (by
      rw [← ends_spec e, ← ends_spec f, h.1, h.2]))
    have key' : ¬ ((ends e).2 = (ends f).1 ∧ (ends e).1 = (ends f).2) := fun h => hf (Subtype.ext (by
      rw [← ends_spec e, ← ends_spec f, h.1, h.2, Sym2.eq_swap]))
    simp only [Sum.inl.injEq]
    split_ifs <;> simp_all
  · simp

/-- Vertices that are not adjacent commute. -/
theorem lie_not_adj {a b : V} (h : ¬ G.Adj a b) : ⁅(basis K (.inl a) : GraphLie K G), (basis K (.inl b) : GraphLie K G)⁆ = 0 := by
  classical
  rw [lie_def]
  refine Finset.sum_eq_zero fun e _ => ?_
  have he : s((ends e).1, (ends e).2) ∈ G.edgeSet := by rw [ends_spec]; exact e.2
  have he : G.Adj (ends e).1 (ends e).2 := he
  have k1 : ¬ (a = (ends e).2 ∧ b = (ends e).1) := fun h' => h (by rw [h'.1, h'.2]; exact he.symm)
  have k2 : ¬ (a = (ends e).1 ∧ b = (ends e).2) := fun h' => h (by rw [h'.1, h'.2]; exact he)
  rw [coeff, coord_basis, coord_basis, coord_basis, coord_basis]
  simp only [Sum.inl.injEq]
  split_ifs <;> simp_all

/-! ### The Chevalley–Eilenberg complex -/

open ExteriorAlgebra

/-- Contraction with a coordinate. -/
noncomputable def con (g : V ⊕ G.edgeSet) : ExteriorAlgebra K (GraphLie K G) →ₗ[K] ExteriorAlgebra K (GraphLie K G) :=
  CliffordAlgebra.contractLeft (coord g)

omit [Fintype G.edgeSet] in
theorem con_ι_mul (g : V ⊕ G.edgeSet) (a : GraphLie K G) (w : ExteriorAlgebra K (GraphLie K G)) :
    con g (ι K a * w) = coord g a • w - ι K a * con g w := CliffordAlgebra.contractLeft_ι_mul _ a w

omit [Fintype G.edgeSet] in
theorem con_one (g : V ⊕ G.edgeSet) : con (K := K) g 1 = 0 := CliffordAlgebra.contractLeft_one _ _

omit [Fintype G.edgeSet] in
theorem con_algebraMap (g : V ⊕ G.edgeSet) (c : K) : con g (algebraMap K (ExteriorAlgebra K (GraphLie K G)) c) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap _ _ _

/-- The contribution of one edge to the differential. -/
noncomputable def dEdge (e : G.edgeSet) : ExteriorAlgebra K (GraphLie K G) →ₗ[K] ExteriorAlgebra K (GraphLie K G) :=
  LinearMap.mulLeft K (ι K (basis K (.inr e))) ∘ₗ con (.inl (ends e).1) ∘ₗ con (.inl (ends e).2)

/-- The Chevalley–Eilenberg differential of the Lie algebra of a graph. See `d_formula`. -/
noncomputable def d : ExteriorAlgebra K (GraphLie K G) →ₗ[K] ExteriorAlgebra K (GraphLie K G) := ∑ e, dEdge e

/-- The action of a Lie algebra element on the exterior algebra, for `d_ι_mul`. -/
noncomputable def ad (a : GraphLie K G) : ExteriorAlgebra K (GraphLie K G) →ₗ[K] ExteriorAlgebra K (GraphLie K G) :=
  ∑ e, LinearMap.mulLeft K (ι K (basis K (.inr e))) ∘ₗ
    (coord (.inl (ends e).2) a • con (.inl (ends e).1) - coord (.inl (ends e).1) a • con (.inl (ends e).2))

omit [Fintype G.edgeSet] in
theorem ι_mul_swap (a b : GraphLie K G) (w : ExteriorAlgebra K (GraphLie K G)) :
    ι K a * (ι K b * w) = - (ι K b * (ι K a * w)) := by
  rw [← mul_assoc, ← mul_assoc, ← neg_mul]
  congr 1
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)

theorem d_ι_mul (a : GraphLie K G) (w : ExteriorAlgebra K (GraphLie K G)) :
    d (ι K a * w) = ad a w - ι K a * d w := by
  simp only [d, ad, LinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [dEdge, LinearMap.comp_apply, LinearMap.mulLeft_apply, con_ι_mul, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, mul_sub, mul_smul_comm]
  rw [ι_mul_swap (basis K (.inr e)) a]
  module

theorem ad_ι_mul (a b : GraphLie K G) (w : ExteriorAlgebra K (GraphLie K G)) :
    ad a (ι K b * w) = ι K ⁅a, b⁆ * w + ι K b * ad a w := by
  simp only [ad, lie_def, map_sum, Finset.sum_mul, LinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, con_ι_mul, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, mul_sub, mul_smul_comm, smul_mul_assoc, coeff, smul_sub]
  rw [ι_mul_swap (basis K (.inr e)) b, ι_mul_swap (basis K (.inr e)) b]
  module

theorem d_one : d (1 : ExteriorAlgebra K (GraphLie K G)) = 0 := by
  simp [d, dEdge, con_one]

theorem ad_one (a : GraphLie K G) : ad a (1 : ExteriorAlgebra K (GraphLie K G)) = 0 := by
  simp [ad, con_one]

/-- The product of the factors `m k` with `k` in the list `l`. -/
noncomputable def wedge {n : ℕ} (m : Fin n → GraphLie K G) (l : List (Fin n)) : ExteriorAlgebra K (GraphLie K G) :=
  (l.map fun k => ι K (m k)).prod

omit [Fintype G.edgeSet] in
theorem wedge_zero (m : Fin 0 → GraphLie K G) : wedge m (List.finRange 0) = 1 := by simp [wedge]

omit [Fintype G.edgeSet] in
theorem wedge_map_succ {n : ℕ} (m : Fin (n + 1) → GraphLie K G) (l : List (Fin n)) :
    wedge m (l.map Fin.succ) = wedge (fun k => m k.succ) l := by
  rw [wedge, wedge, List.map_map]; rfl

omit [Fintype G.edgeSet] in
theorem wedge_cons {n : ℕ} (m : Fin n → GraphLie K G) (i : Fin n) (l : List (Fin n)) :
    wedge m (i :: l) = ι K (m i) * wedge m l := by simp [wedge]

omit [Fintype G.edgeSet] in
theorem wedge_filter_succ {n : ℕ} (m : Fin (n + 1) → GraphLie K G) (p : Fin (n + 1) → Prop) [DecidablePred p] :
    wedge m ((List.finRange (n + 1)).filter fun k => p k) =
      if p 0 then ι K (m 0) * wedge (fun k => m k.succ) ((List.finRange n).filter fun k => p k.succ)
      else wedge (fun k => m k.succ) ((List.finRange n).filter fun k => p k.succ) := by
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  split_ifs with h1 h2 h2
  · rw [wedge_cons, wedge_map_succ]; rfl
  · simp at h1; exact (h2 h1).elim
  · simp at h1; exact (h1 h2).elim
  · rw [wedge_map_succ]; rfl

theorem ad_formula (a : GraphLie K G) : ∀ {n : ℕ} (m : Fin n → GraphLie K G),
    ad a (wedge m (List.finRange n)) =
      ∑ j : Fin n, (-1 : K) ^ (j : ℕ) • (ι K ⁅a, m j⁆ * wedge m ((List.finRange n).filter fun k => k ≠ j))
  | 0, m => by rw [wedge_zero, ad_one]; simp
  | n + 1, m => by
    rw [List.finRange_succ, wedge_cons, wedge_map_succ, ad_ι_mul, ad_formula a, Fin.sum_univ_succ, ← List.finRange_succ]
    congr 1
    · rw [wedge_filter_succ]; simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [wedge_filter_succ, ite_eq_left (Fin.succ_ne_zero j).symm, ι_mul_swap ⁅a, m j.succ⁆, Fin.val_succ, pow_succ,
        mul_smul_comm]
      simp only [ne_eq, Fin.succ_inj]
      module

/-- **The Chevalley–Eilenberg formula.** With indices starting at `0`,
`d (m₀ ∧ ⋯ ∧ mₙ₋₁) = ∑_{i < j} (-1)^(i + j + 1) [mᵢ, mⱼ] ∧ m₀ ∧ ⋯ (without mᵢ and mⱼ) ⋯ ∧ mₙ₋₁`. -/
theorem d_formula : ∀ {n : ℕ} (m : Fin n → GraphLie K G),
    d (wedge m (List.finRange n)) = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      (-1 : K) ^ ((i : ℕ) + (j : ℕ) + 1) •
        (ι K ⁅m i, m j⁆ * wedge m ((List.finRange n).filter fun k => k ≠ i ∧ k ≠ j))
  | 0, m => by rw [wedge_zero, d_one]; simp
  | n + 1, m => by
    rw [List.finRange_succ, wedge_cons, wedge_map_succ, d_ι_mul, ad_formula, d_formula, Fin.sum_univ_succ,
      ← List.finRange_succ, sub_eq_add_neg]
    congr 1
    · rw [Fin.sum_Ioi_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [wedge_filter_succ, ite_eq_right (by simp)]
      simp only [ne_eq, Fin.succ_inj, Fin.succ_ne_zero, not_false_eq_true, true_and, Fin.val_zero, Fin.val_succ]
      congr 1; ring
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_Ioi_succ, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [wedge_filter_succ, ite_eq_left ⟨(Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm⟩,
        ι_mul_swap ⁅m i.succ, m j.succ⁆, mul_smul_comm]
      simp only [ne_eq, Fin.succ_inj, Fin.val_succ]
      rw [show (i : ℕ) + 1 + ((j : ℕ) + 1) + 1 = (i : ℕ) + j + 1 + 2 by ring, pow_add _ _ 2, neg_one_sq, mul_one,
        smul_neg]

/-! ### Weights -/

variable [DecidableEq V]

/-- The weight of a vertex or an edge. -/
noncomputable def wt : V ⊕ G.edgeSet → V → ℤ
  | .inl v => Pi.single v 1
  | .inr e => Pi.single (ends e).1 1 + Pi.single (ends e).2 1

variable (K) in
/-- The product of basis elements. -/
noncomputable def mono (l : List (V ⊕ G.edgeSet)) : ExteriorAlgebra K (GraphLie K G) :=
  (l.map fun g => ι K (basis K g)).prod

variable (K G) in
/-- The part of the exterior algebra of weight `μ` and degree `k`. -/
noncomputable def piece (μ : V → ℤ) (k : ℤ) : Submodule K (ExteriorAlgebra K (GraphLie K G)) :=
  Submodule.span K {w | ∃ l, (l.map wt).sum = μ ∧ (l.length : ℤ) = k ∧ mono K l = w}

end GraphLie

/-- A graph is granular if for every weight the homology of its Lie algebra is nonzero in at most one degree. -/
def IsGranular [Fintype G.edgeSet] [DecidableEq V] : Prop :=
  ∀ μ : V → ℤ, ∃ k₀ : ℤ, ∀ k ≠ k₀, ∀ z ∈ GraphLie.piece K G μ k, GraphLie.d z = 0 →
    ∃ y ∈ GraphLie.piece K G μ (k + 1), GraphLie.d y = z

end Granular
