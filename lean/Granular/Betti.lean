import Granular.Bridge
import Granular.CycleGraph
import Granular.Euler
import Granular.Trace

/-!
# Dimensions of the homology of cycles

The Euler characteristics of a graph are the coefficients of `∏ (1 - z_v) ∏ (1 - z_u z_v)`, over the vertices `v` and the
edges `uv`. For a cycle this polynomial is a trace. Together with granularity this gives the dimension of the homology.
-/

namespace Granular
universe u v
open Module SimpleGraph
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]

namespace Cx
open Poly
variable {C D : Cx K V} {P : Poly V}

/-- The coefficients of the polynomial `P` are the Euler characteristics of the pieces of `C`. -/
def HasChi (C : Cx K V) (P : Poly V) : Prop := ∃ B : GB C.W, ∀ μ, B.chi μ = P.coeff μ

omit [DecidableEq V] in
open Classical in
theorem pt_mem (μ : V → ℤ) (k : ℤ) (x : K) : x ∈ (if μ = 0 ∧ k = 0 then ⊤ else ⊥ : Submodule K K) ↔
    ∀ j, (Basis.singleton Unit K : Basis Unit K K).repr x j ≠ 0 → (0 : V → ℤ) = μ ∧ (0 : ℤ) = k := by
  simp only [Basis.singleton_repr]
  split_ifs with hc
  · simp [hc.1, hc.2]
  · rw [Submodule.mem_bot]
    exact ⟨fun hx _ hx' => (hx' hx).elim, fun H => by_contra fun hx => hc ((H () hx).imp Eq.symm Eq.symm)⟩

/-- The graded basis of the complex of the empty graph. -/
noncomputable def ptGB : GB (pt : Cx K V).W where
  ι := Unit
  b := (Basis.singleton Unit K : Basis Unit K K)
  w _ := 0
  g _ := 0
  mem μ k x := pt_mem (K := K) μ k x

open Classical in
theorem pt_chi : HasChi (pt : Cx K V) 1 := by
  refine ⟨ptGB, fun μ => ?_⟩
  have h : (1 : Poly V) = ((1 : ℤ) : Poly V) := Int.cast_one.symm
  rw [h, coeff_int, GB.chi]
  change ∑ _j : Unit, _ = _
  rw [Fintype.sum_unique]
  change (if (0 : V → ℤ) = μ then ((0 : ℤ).negOnePow : ℤ) else 0) = _
  simp [eq_comm]

theorem HasChi.addVertex (h : HasChi C P) (p : V) : HasChi (C.addVertex p) (fv p * P) := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B.shift (Pi.single p 1), fun μ => by rw [B.shift_chi, hB, hB, coeff_fv_mul]⟩

theorem HasChi.addEdge (h : HasChi C P) (a b : V) : HasChi (C.addEdge a b) (fe (a, b) * P) := by
  obtain ⟨B, hB⟩ := h
  have e : (fun μ k => (C.W μ k).prod (C.W (μ - (Pi.single a 1 + Pi.single b 1)) (k - 1))) = (C.addEdge a b).W := by
    funext μ k; rw [← sub_sub]
  rw [HasChi, ← e]
  exact ⟨B.shift (Pi.single a 1 + Pi.single b 1), fun μ => by rw [B.shift_chi, hB, hB, coeff_fe_mul]⟩

theorem HasChi.gr (h : HasChi C P) (vs : List V) : ∀ es : List (V × V),
    HasChi (gr C vs es) ((es.map fe).prod * ((vs.map fv).prod * P))
  | [] => by
    rw [List.map_nil, List.prod_nil, one_mul]
    induction vs with
    | nil => simpa [gr_nil] using h
    | cons v vs ih => rw [gr_vertex, List.map_cons, List.prod_cons, mul_assoc]; exact ih.addVertex v
  | e :: es => by rw [gr_edge, List.map_cons, List.prod_cons, mul_assoc]; exact (HasChi.gr h vs es).addEdge e.1 e.2

theorem HasChi.of_eqv (h : HasChi D P) (e : Eqv C D) : HasChi C P := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨f⟩ := e.symm
  exact ⟨B.transfer f.e f.hW, hB⟩

theorem cycle_chi (n : ℕ) (r : Fin (n + 3)) : HasChi (gcx K (cycleGraph (n + 3)) Finset.univ) (trc (r :: rest r) 1 0 0 1) := by
  refine HasChi.of_eqv ?_ (cycle_eqv r)
  rw [← cycle_poly]
  have := (pt_chi.addVertex (K := K) r).gr (rest r) (pathE r (rest r) r)
  convert this using 1
  ring

end Cx

namespace GraphLie
variable {G : SimpleGraph V}

omit [DecidableEq V] in
theorem span_mono : Submodule.span K (Set.range (mono K (G := G))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have step : ∀ (a : GraphLie K G) (y : ExteriorAlgebra K (GraphLie K G)), y ∈ Submodule.span K (Set.range (mono K (G := G))) →
      ExteriorAlgebra.ι K a * y ∈ Submodule.span K (Set.range (mono K (G := G))) := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨l, rfl⟩ := h
      refine Finsupp.induction_linear (motive := fun a : (V ⊕ G.edgeSet) →₀ K =>
        ExteriorAlgebra.ι K (show GraphLie K G from a) * mono K l ∈ Submodule.span K (Set.range (mono K (G := G)))) a ?_ ?_ ?_
      · change ExteriorAlgebra.ι K (0 : GraphLie K G) * _ ∈ _
        rw [map_zero, zero_mul]; exact Submodule.zero_mem _
      · intro a b ha hb
        change ExteriorAlgebra.ι K ((show GraphLie K G from a) + (show GraphLie K G from b)) * _ ∈ _
        rw [map_add, add_mul]; exact Submodule.add_mem _ ha hb
      · intro g c
        have e : (show GraphLie K G from Finsupp.single g c) = c • basis K g := by
          change Finsupp.single g c = c • Finsupp.single g (1 : K); simp
        rw [e, map_smul, smul_mul_assoc, ← mono_cons]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp [mono]⟩)
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | ι_mul x m hx => exact step m x hx

variable [Fintype V] [Fintype G.edgeSet]

/-- The exterior algebra of the Lie algebra has a finite graded basis with the Euler characteristics given by `P`. -/
theorem graded {P : Poly V} (h : Cx.HasChi (Cx.gcx K G Finset.univ) P) :
    (∃ B : GB (piece K G), ∀ μ, B.chi μ = P.coeff μ) ∧ (∀ x, d (d x) = (0 : ExteriorAlgebra K (GraphLie K G))) ∧
      ∀ μ k x, x ∈ piece K G μ k → d x ∈ piece K G μ (k - 1) := by
  obtain ⟨C, e, ⟨F⟩⟩ := gcx_model K G
  obtain ⟨B, hB⟩ := h.of_eqv e.symm
  have surj : Function.Surjective F.f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← span_mono, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    obtain ⟨m, -, hm⟩ := F.surj (Submodule.subset_span ⟨l, rfl, rfl, rfl⟩)
    exact ⟨m, hm⟩
  refine ⟨⟨B.transfer (LinearEquiv.ofBijective F.f ⟨fun _ _ h => F.injective h, surj⟩) fun μ k m => ⟨fun hm => ?_, F.W⟩, hB⟩,
    fun x => ?_, fun μ k x hx => ?_⟩
  · obtain ⟨m', h1, h2⟩ := F.surj hm
    exact F.injective h2 ▸ h1
  · obtain ⟨m, rfl⟩ := surj x
    rw [← F.d, ← F.d, C.dd, map_zero]
  · obtain ⟨m, hm, rfl⟩ := F.surj hx
    rw [← F.d]; exact F.W (C.dW hm)

end GraphLie
end Granular
