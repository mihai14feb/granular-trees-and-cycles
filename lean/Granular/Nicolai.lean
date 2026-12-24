import Granular.Fermions
import Granular.Poincare
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# The ground states of the periodic Nicolai model

The state space of the periodic Nicolai model on `2 * (n + 3)` sites is the exterior algebra of the Lie algebra of the cycle with
`n + 3` vertices: the even sites are the vertices and the odd sites are the edges. The supercharge corresponds to the
Chevalley–Eilenberg differential. So the states of energy zero are counted by the homology of the cycle, for every number of
fermions.
-/

namespace Granular
open Module SimpleGraph GraphLie Fermi

/-! ### The exterior algebra as a state space -/

section general
variable {V : Type} {G : SimpleGraph V} {s : ℕ}

/-- The data that identify the vertices and edges with sites, with a sign for every generator. -/
structure Sites (G : SimpleGraph V) (s : ℕ) where
  site : V ⊕ G.edgeSet → Fin s
  bij : Function.Bijective site
  σ : V ⊕ G.edgeSet → ℂ
  σ_inl : ∀ v, σ (.inl v) = 1
  σ_ne : ∀ g, σ g ≠ 0

variable (D : Sites G s)

namespace Sites

/-- The creation operator of an element of the Lie algebra. -/
noncomputable def create : GraphLie ℂ G →ₗ[ℂ] Module.End ℂ (Fock s) :=
  Finsupp.linearCombination ℂ fun g => D.σ g • cd (D.site g)

theorem create_basis (g : V ⊕ G.edgeSet) (ψ : Fock s) : D.create (basis ℂ g) ψ = D.σ g • cd (D.site g) ψ := by
  have : D.create (basis ℂ g) = D.σ g • cd (D.site g) := (Finsupp.linearCombination_single ℂ 1 g).trans (one_smul _ _)
  rw [this, LinearMap.smul_apply]

/-- Induction over the elements of the Lie algebra. -/
theorem lie_induction {p : GraphLie ℂ G → Prop} (h0 : p 0) (ha : ∀ a b, p a → p b → p (a + b))
    (hs : ∀ (r : ℂ) g, p (r • basis ℂ g)) (a : GraphLie ℂ G) : p a := by
  refine Finsupp.induction_linear (motive := fun a : (V ⊕ G.edgeSet) →₀ ℂ => p a) a h0 ha fun g r => ?_
  have e : (Finsupp.single g r : (V ⊕ G.edgeSet) →₀ ℂ) = r • Finsupp.single g (1 : ℂ) := by simp
  rw [e]; exact hs r g

theorem create_anticomm (a b : GraphLie ℂ G) (ψ : Fock s) : D.create a (D.create b ψ) = -D.create b (D.create a ψ) := by
  induction a using lie_induction with
  | h0 => simp
  | ha a a' h h' => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, h, h', map_add, neg_add]
  | hs r g =>
    induction b using lie_induction with
    | h0 => simp
    | ha b b' h h' => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, h, h', neg_add]
    | hs r' g' =>
      simp only [map_smul, LinearMap.smul_apply, create_basis]
      rw [cd_anticomm (D.site g) (D.site g')]
      module

theorem create_sq (a : GraphLie ℂ G) : D.create a * D.create a = 0 := by
  refine LinearMap.ext fun ψ => ?_
  have h := D.create_anticomm a a ψ
  have h2 : (2 : ℂ) • D.create a (D.create a ψ) = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The state without fermions. -/
noncomputable def vac : Fock s := EuclideanSpace.single ∅ 1

/-- The state of an element of the exterior algebra. -/
noncomputable def toFock : ExteriorAlgebra ℂ (GraphLie ℂ G) →ₗ[ℂ] Fock s :=
  LinearMap.applyₗ (vac : Fock s) ∘ₗ (ExteriorAlgebra.lift ℂ ⟨D.create, D.create_sq⟩).toLinearMap

theorem toFock_one : D.toFock 1 = vac := by simp [toFock]

theorem toFock_algebraMap (r : ℂ) : D.toFock (algebraMap ℂ _ r) = r • vac := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, toFock_one]

theorem toFock_ι_mul (a : GraphLie ℂ G) (x : ExteriorAlgebra ℂ (GraphLie ℂ G)) :
    D.toFock (ExteriorAlgebra.ι ℂ a * x) = D.create a (D.toFock x) := by
  simp [toFock]

theorem c_vac (j : Fin s) : c j vac = 0 := by
  ext S
  rw [c_apply]
  split_ifs
  · rfl
  · rw [vac, PiLp.single_apply, ite_eq_right (Finset.insert_ne_empty j S), mul_zero]; rfl

theorem c_create (v : V) (a : GraphLie ℂ G) (ψ : Fock s) :
    c (D.site (.inl v)) (D.create a ψ) = coord (.inl v) a • ψ - D.create a (c (D.site (.inl v)) ψ) := by
  classical
  induction a using lie_induction with
  | h0 => simp
  | ha a b h h' => simp only [map_add, LinearMap.add_apply, h, h']; module
  | hs r g =>
    simp only [map_smul, LinearMap.smul_apply, create_basis, c_cd_anticomm, coord_basis, D.bij.injective.eq_iff]
    by_cases hg : g = .inl v
    · subst hg; simp [D.σ_inl, smul_sub]
    · rw [ite_eq_right hg, ite_eq_right (Ne.symm hg)]; simp

theorem toFock_con (v : V) (x : ExteriorAlgebra ℂ (GraphLie ℂ G)) :
    D.toFock (con (.inl v) x) = c (D.site (.inl v)) (D.toFock x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h1 := con_algebraMap (K := ℂ) (G := G) (.inl v) r
    have h2 := D.toFock_algebraMap r
    change D.toFock (con (.inl v) (algebraMap ℂ (ExteriorAlgebra ℂ (GraphLie ℂ G)) r)) =
      c _ (D.toFock (algebraMap ℂ (ExteriorAlgebra ℂ (GraphLie ℂ G)) r))
    rw [h1, h2, map_zero, map_smul, c_vac, smul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | ι_mul x a hx =>
    change D.toFock (con (.inl v) (ExteriorAlgebra.ι ℂ a * x)) = c _ (D.toFock (ExteriorAlgebra.ι ℂ a * x))
    rw [con_ι_mul, map_sub, map_smul, toFock_ι_mul, toFock_ι_mul, hx, c_create]

theorem create_mem (a : GraphLie ℂ G) {k : ℤ} {ψ : Fock s} (h : ψ ∈ sector k) : D.create a ψ ∈ sector (k + 1) := by
  induction a using lie_induction with
  | h0 => rw [map_zero]; exact Submodule.zero_mem _
  | ha a b h h' => rw [map_add]; exact Submodule.add_mem _ h h'
  | hs r g =>
    rw [map_smul, LinearMap.smul_apply, create_basis]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (cd_mem h))

theorem vac_mem : (vac : Fock s) ∈ sector 0 := fun S hS => by
  rw [vac, PiLp.single_apply, ite_eq_right]
  rintro rfl; simp at hS

theorem toFock_mem : ∀ (k : ℕ) {x : ExteriorAlgebra ℂ (GraphLie ℂ G)}, x ∈ ⋀[ℂ]^k (GraphLie ℂ G) → D.toFock x ∈ sector (k : ℤ)
  | 0, x, hx => by
    rw [ExteriorAlgebra.exteriorPower, pow_zero] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    rw [toFock_algebraMap]
    exact Submodule.smul_mem _ _ vac_mem
  | k + 1, x, hx => by
    rw [ExteriorAlgebra.exteriorPower, pow_succ'] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha y hy =>
      obtain ⟨a, rfl⟩ := ha
      rw [toFock_ι_mul]
      push_cast
      exact D.create_mem a (toFock_mem k hy)
    | add y _ z _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz

theorem cd_single {j : Fin s} {T : Finset (Fin s)} (h : j ∉ T) :
    cd j (EuclideanSpace.single T 1) = sgn j T • EuclideanSpace.single (insert j T) (1 : ℂ) := by
  ext S
  rw [cd_apply, PiLp.smul_apply, PiLp.single_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hS : S = insert j T
  · subst hS
    rw [ite_eq_left (Finset.mem_insert_self j T), Finset.erase_insert h, ite_eq_left rfl, ite_eq_left rfl, sgn_insert_self]
  · rw [ite_eq_right hS, mul_zero]
    split_ifs with h1 h2
    · exact (hS (by rw [← h2, Finset.insert_erase h1])).elim
    · rw [mul_zero]
    · rfl

theorem single_mem (S : Finset (Fin s)) :
    EuclideanSpace.single S (1 : ℂ) ∈ (⋀[ℂ]^S.card (GraphLie ℂ G)).map D.toFock := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by rw [ExteriorAlgebra.exteriorPower, Finset.card_empty, pow_zero]; exact Submodule.one_le.1 le_rfl, D.toFock_one⟩
  | insert j T hj ih =>
    obtain ⟨x, hx, h⟩ := ih
    obtain ⟨g, rfl⟩ := D.bij.surjective j
    refine ⟨ExteriorAlgebra.ι ℂ ((sgn (D.site g) T * (D.σ g)⁻¹) • basis ℂ g) * x, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hj, ExteriorAlgebra.exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul ⟨_, rfl⟩ hx
    · rw [toFock_ι_mul, h, map_smul, LinearMap.smul_apply, create_basis, cd_single hj, smul_smul, smul_smul,
        show sgn (D.site g) T * (D.σ g)⁻¹ * D.σ g * sgn (D.site g) T = (D.σ g)⁻¹ * D.σ g * (sgn (D.site g) T * sgn (D.site g) T) by
          ring, inv_mul_cancel₀ (D.σ_ne g), sgn_mul_self, one_mul, one_smul]

theorem sum_single (ψ : Fock s) : ψ = ∑ S, ψ S • EuclideanSpace.single S (1 : ℂ) := by
  ext T
  simp [Finset.sum_apply, Pi.single_apply]

/-- The `k`-th exterior power is the space of the states with `k` fermions. -/
theorem map_power (k : ℕ) : (⋀[ℂ]^k (GraphLie ℂ G)).map D.toFock = sector (k : ℤ) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact D.toFock_mem k hx
  · intro ψ hψ
    rw [sum_single ψ]
    refine Submodule.sum_mem _ fun S _ => ?_
    by_cases h : S.card = k
    · subst h; exact Submodule.smul_mem _ _ (D.single_mem S)
    · rw [hψ S (by exact_mod_cast h), zero_smul]; exact Submodule.zero_mem _

theorem surjective : Function.Surjective D.toFock := by
  intro ψ
  have : ψ ∈ LinearMap.range D.toFock := by
    rw [sum_single ψ]
    refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ ?_
    obtain ⟨x, -, h⟩ := D.single_mem S
    exact ⟨x, h⟩
  exact this

/-- A basis of the exterior algebra. -/
noncomputable def extBasis : Basis (Finset (Fin s)) ℂ (ExteriorAlgebra ℂ (GraphLie ℂ G)) :=
  Module.Basis.ExteriorAlgebra
    ((Finsupp.basisSingleOne (R := ℂ) (ι := V ⊕ G.edgeSet) : Basis _ ℂ (GraphLie ℂ G)).reindex (Equiv.ofBijective _ D.bij))

theorem injective : Function.Injective D.toFock := by
  have : FiniteDimensional ℂ (ExteriorAlgebra ℂ (GraphLie ℂ G)) := Module.Finite.of_basis D.extBasis
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 D.surjective
  rw [finrank_eq_card_basis D.extBasis, finrank_euclideanSpace]

end Sites
end general
/-! ### The periodic chain -/

section chain
variable {n : ℕ}

theorem one_ne : (1 : Fin (n + 3)) ≠ 0 := fun h => by simpa using congrArg Fin.val h

/-- The edge from `i` to `i + 1`. -/
def edge (i : Fin (n + 3)) : (cycleGraph (n + 3)).edgeSet :=
  ⟨s(i, i + 1), by rw [SimpleGraph.mem_edgeSet, cycleGraph_adj (n := n + 1)]; right; exact add_sub_cancel_left _ _⟩

theorem edge_bijective : Function.Bijective (edge (n := n)) := by
  constructor
  · intro i j h
    rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h, -⟩ | ⟨h, h'⟩
    · exact h
    · rw [h, add_assoc] at h'
      exact (Cx.two_ne (by simpa using h')).elim
  · rintro ⟨e, he⟩
    induction e with | _ x y =>
    rw [SimpleGraph.mem_edgeSet, cycleGraph_adj (n := n + 1)] at he
    rcases he with h | h
    · exact ⟨y, Subtype.ext (by change s(y, y + 1) = _; rw [Sym2.eq_swap, ← h, add_sub_cancel])⟩
    · exact ⟨x, Subtype.ext (by change s(x, x + 1) = _; rw [← h, add_sub_cancel])⟩

/-- The number of an edge. -/
noncomputable def num (e : (cycleGraph (n + 3)).edgeSet) : Fin (n + 3) := (Equiv.ofBijective _ edge_bijective).symm e

theorem num_edge (i : Fin (n + 3)) : num (edge i) = i := (Equiv.ofBijective _ edge_bijective).symm_apply_apply i
theorem edge_num (e : (cycleGraph (n + 3)).edgeSet) : edge (num e) = e := (Equiv.ofBijective _ edge_bijective).apply_symm_apply e

open Classical in
/-- Vertices are the sites `2 i`, edges the sites `2 i + 1`. The sign of an edge is given by the order of its ends in `ends`. -/
noncomputable def sites (n : ℕ) : Sites (cycleGraph (n + 3)) (2 * (n + 3)) where
  site
    | .inl v => ⟨2 * v, by omega⟩
    | .inr e => ⟨2 * num e + 1, by omega⟩
  bij := by
    constructor
    · rintro (v | e) (w | f) h
      · have := congrArg Fin.val h
        simp only at this
        exact congrArg _ (Fin.ext (by omega))
      · have := congrArg Fin.val h
        simp only at this
        omega
      · have := congrArg Fin.val h
        simp only at this
        omega
      · have := congrArg Fin.val h
        simp only at this
        have : num e = num f := Fin.ext (by omega)
        rw [← edge_num e, this, edge_num]
    · intro j
      have hj := j.isLt
      rcases Nat.even_or_odd' (j : ℕ) with ⟨k, h | h⟩
      · exact ⟨.inl ⟨k, by omega⟩, Fin.ext h.symm⟩
      · exact ⟨.inr (edge ⟨k, by omega⟩), Fin.ext (by simp only [num_edge]; exact h.symm)⟩
  σ
    | .inl _ => 1
    | .inr e => if (ends e).1 = num e then -1 else 1
  σ_inl _ := rfl
  σ_ne := by
    rintro (v | e)
    · exact one_ne_zero
    · simp only; split_ifs
      · exact neg_ne_zero.2 one_ne_zero
      · exact one_ne_zero

theorem site_succ (i : Fin (n + 3)) : (sites n).site (.inl (i + 1)) = next i := by
  refine Fin.ext ?_
  change 2 * ((i + 1 : Fin (n + 3)) : ℕ) = (2 * (i : ℕ) + 2) % (2 * (n + 3))
  rw [Fin.val_add, show ((1 : Fin (n + 3)) : ℕ) = 1 by simp, ← Nat.mul_mod_mul_left]
  rfl

/-- The supercharge is the Chevalley–Eilenberg differential. -/
theorem toFock_d (x : ExteriorAlgebra ℂ (GraphLie ℂ (cycleGraph (n + 3)))) :
    (sites n).toFock (GraphLie.d x) = supercharge (n + 3) ((sites n).toFock x) := by
  rw [GraphLie.d, supercharge, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    ← Equiv.sum_comp (Equiv.ofBijective _ (edge_bijective (n := n)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize hψ : (sites n).toFock x = ψ
  rw [show (Equiv.ofBijective _ (edge_bijective (n := n))) i = edge i from rfl]
  simp only [dEdge, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [Sites.toFock_ι_mul, Sites.toFock_con, Sites.toFock_con, hψ, Sites.create_basis, c_cd_anticomm,
    ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this), zero_sub]
  have hs : (sites n).site (.inr (edge i)) = ⟨2 * i + 1, by omega⟩ := Fin.ext (by
    change 2 * (num (edge i) : ℕ) + 1 = _; rw [num_edge])
  have hi : (sites n).site (.inl i) = ⟨2 * i, by omega⟩ := rfl
  have hσ : (sites n).σ (.inr (edge i)) = if (ends (edge i)).1 = i then -1 else 1 := by
    change (if (ends (edge i)).1 = num (edge i) then (-1 : ℂ) else 1) = _
    rw [num_edge]
  have he : s((ends (edge i)).1, (ends (edge i)).2) = s(i, i + 1) := ends_spec (edge i)
  rw [hs, hσ]
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, ite_eq_left rfl, site_succ, hi, neg_smul, one_smul]
  · rw [h1, h2, ite_eq_right (by simp), site_succ, hi, one_smul, c_anticomm, map_neg]

theorem supercharge_sq (ψ : Fock (2 * (n + 3))) : supercharge (n + 3) (supercharge (n + 3) ψ) = 0 := by
  obtain ⟨-, hd, -⟩ := GraphLie.graded (K := ℂ) (Cx.cycle_chi (K := ℂ) n 0)
  obtain ⟨x, rfl⟩ := (sites n).surjective ψ
  rw [← toFock_d, ← toFock_d, hd, map_zero]

theorem finrank_map_toFock (p : Submodule ℂ (ExteriorAlgebra ℂ (GraphLie ℂ (cycleGraph (n + 3))))) :
    finrank ℂ (p.map (sites n).toFock) = finrank ℂ p :=
  (Submodule.equivMapOfInjective _ (sites n).injective p).finrank_eq.symm

theorem map_d (p : Submodule ℂ (ExteriorAlgebra ℂ (GraphLie ℂ (cycleGraph (n + 3))))) :
    (p.map (sites n).toFock).map (supercharge (n + 3)) = (p.map GraphLie.d).map (sites n).toFock := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun x => (toFock_d x).symm

theorem ker_d (p : Submodule ℂ (ExteriorAlgebra ℂ (GraphLie ℂ (cycleGraph (n + 3))))) :
    LinearMap.ker (supercharge (n + 3)) ⊓ p.map (sites n).toFock = (LinearMap.ker GraphLie.d ⊓ p).map (sites n).toFock := by
  ext ψ
  constructor
  · rintro ⟨h, x, hx, rfl⟩
    refine ⟨x, ⟨(sites n).injective ?_, hx⟩, rfl⟩
    rw [toFock_d, map_zero]; exact h
  · rintro ⟨x, ⟨h, hx⟩, rfl⟩
    refine ⟨?_, x, hx, rfl⟩
    change supercharge (n + 3) ((sites n).toFock x) = 0
    rw [← toFock_d, LinearMap.mem_ker.1 h, map_zero]

/-- **Ground states of the periodic Nicolai model.** On `2 * (n + 3)` sites the space of the states of energy zero with exactly `f`
fermions has the dimension given by the coefficient of `X ^ f` in `poincare (n + 3)`. -/
theorem nicolai_sector (n f : ℕ) :
    (finrank ℂ ↥(LinearMap.ker (hamiltonian (n + 3)) ⊓ sector (f : ℤ)) : ℤ) = (poincare (n + 3)).coeff f := by
  have : FiniteDimensional ℂ (ExteriorAlgebra ℂ (GraphLie ℂ (cycleGraph (n + 3)))) := Module.Finite.of_basis (sites n).extBasis
  have h := finrank_laplace (supercharge (n + 3)) (A := sector (f : ℤ)) (B := sector ((f + 1 : ℕ) : ℤ))
    (fun ψ hψ => by have := supercharge_mem hψ; push_cast at this; rwa [add_sub_cancel_right] at this) supercharge_sq
    (fun ψ hψ => by have := adjoint_supercharge_mem hψ; exact_mod_cast this)
  rw [← (sites n).map_power, ← (sites n).map_power, map_d, ker_d, finrank_map_toFock, finrank_map_toFock] at h
  have le : (⋀[ℂ]^(f + 1) (GraphLie ℂ (cycleGraph (n + 3)))).map GraphLie.d ≤
      LinearMap.ker GraphLie.d ⊓ ⋀[ℂ]^f (GraphLie ℂ (cycleGraph (n + 3))) := by
    obtain ⟨⟨B, -⟩, hd, hW⟩ := GraphLie.graded (K := ℂ) (Cx.cycle_chi (K := ℂ) n 0)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hd x, ?_⟩
    have h1 : supercharge (n + 3) ((sites n).toFock x) ∈ sector (f : ℤ) := by
      have := supercharge_mem ((sites n).toFock_mem _ hx); push_cast at this; rwa [add_sub_cancel_right] at this
    rw [← toFock_d, ← (sites n).map_power] at h1
    obtain ⟨y, hy, e⟩ := h1
    exact (sites n).injective e ▸ hy
  have h' := finrank_quot le
  rw [← cycleGraph_poincare ℂ n f, ← (sites n).map_power]
  congr 1
  change _ = finrank ℂ (↥(LinearMap.ker GraphLie.d ⊓ ⋀[ℂ]^f (GraphLie ℂ (cycleGraph (n + 3)))) ⧸ _)
  exact Nat.add_left_cancel (h.trans (h'.symm.trans (Nat.add_comm _ _)))

/-- **The number of ground states of the periodic Nicolai model** on `2 * m` sites, `m = n + 3`, is
`2 ^ m * L m + (2 ^ m - 4 * (-1) ^ m) / 3`, where `L` are the Lucas numbers. -/
theorem nicolai_total (n : ℕ) :
    (finrank ℂ (LinearMap.ker (hamiltonian (n + 3))) : ℤ) =
      2 ^ (n + 3) * lucas (n + 3) + (2 ^ (n + 3) - 4 * (-1) ^ (n + 3)) / 3 := by
  have : FiniteDimensional ℂ (ExteriorAlgebra ℂ (GraphLie ℂ (cycleGraph (n + 3)))) := Module.Finite.of_basis (sites n).extBasis
  have h := finrank_laplace (supercharge (n + 3)) (A := ⊤) (B := ⊤) (fun _ _ => trivial) supercharge_sq (fun _ _ => trivial)
  have top : (⊤ : Submodule ℂ (Fock (2 * (n + 3)))) = (⊤ : Submodule ℂ _).map (sites n).toFock := by
    rw [Submodule.map_top, LinearMap.range_eq_top.2 (sites n).surjective]
  rw [inf_top_eq, top, map_d, ker_d, finrank_map_toFock, finrank_map_toFock, inf_top_eq, Submodule.map_top] at h
  have le : LinearMap.range (GraphLie.d (K := ℂ) (G := cycleGraph (n + 3))) ≤ LinearMap.ker GraphLie.d := by
    obtain ⟨-, hd, -⟩ := GraphLie.graded (K := ℂ) (Cx.cycle_chi (K := ℂ) n 0)
    rintro _ ⟨x, rfl⟩; exact hd x
  have h' := finrank_quot le
  rw [← cycleGraph_total' ℂ n]
  congr 1
  exact Nat.add_left_cancel (h.trans (h'.symm.trans (Nat.add_comm _ _)))

end chain
end Granular
