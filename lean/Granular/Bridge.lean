import Granular.Graph
import Granular.GraphLie

/-!
# The two complexes agree

The complex `gcx K G univ`, built by adjoining one vertex or edge at a time, is the Chevalley–Eilenberg complex of the
Lie algebra of `G`. The comparison map sends a pair `(m, n)` to `m + x ∧ n`, where `x` is the adjoined basis element.
-/

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

open GraphLie ExteriorAlgebra

/-- Left multiplication by a basis element. -/
noncomputable def mulB (g : V ⊕ G.edgeSet) (w : ExteriorAlgebra K (GraphLie K G)) : ExteriorAlgebra K (GraphLie K G) :=
  ι K (basis K g) * w

omit [Fintype G.edgeSet] [DecidableEq V] in
theorem mono_cons (g : V ⊕ G.edgeSet) (l : List (V ⊕ G.edgeSet)) : mono K (g :: l) = ι K (basis K g) * mono K l := by
  simp [mono]

omit [Fintype G.edgeSet] in
theorem mul_piece {μ : V → ℤ} {k : ℤ} (g : V ⊕ G.edgeSet) {w : ExteriorAlgebra K (GraphLie K G)} (h : w ∈ piece K G μ k) :
    ι K (basis K g) * w ∈ piece K G (μ + wt g) (k + 1) := by
  induction h using Submodule.span_induction with
  | mem w h =>
    obtain ⟨l, h1, h2, h3⟩ := h
    refine Submodule.subset_span ⟨g :: l, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, h1, add_comm]
    · rw [List.length_cons]; push_cast; rw [h2]
    · rw [mono_cons, h3]
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

/-- A comparison map from `C` to the exterior algebra, for the generators in `S` and the differential `D`. -/
structure Model (C : Cx K V) (S : Set (V ⊕ G.edgeSet))
    (D : ExteriorAlgebra K (GraphLie K G) →ₗ[K] ExteriorAlgebra K (GraphLie K G)) where
  f : C.M →ₗ[K] ExteriorAlgebra K (GraphLie K G)
  inj : ∀ m, f m = 0 → m = 0
  ann : ∀ v m, f (C.ann v m) = con (.inl v) (f m)
  zero : ∀ g ∉ S, ∀ m, con g (f m) = 0
  d : ∀ m, f (C.d m) = D (f m)
  W : ∀ {μ k m}, m ∈ C.W μ k → f m ∈ piece K G μ k
  mul : ∀ g ∈ S, ∀ {μ k m}, m ∈ C.W μ k → ∃ m' ∈ C.W (μ + wt g) (k + 1), f m' = ι K (basis K g) * f m
  one : ∃ m ∈ C.W 0 0, f m = 1
  anti : ∀ (e : G.edgeSet) w, D (ι K (basis K (.inr e)) * w) = -(ι K (basis K (.inr e)) * D w)

namespace Model
variable {C : Cx K V} {S : Set (V ⊕ G.edgeSet)}
  {D : ExteriorAlgebra K (GraphLie K G) →ₗ[K] ExteriorAlgebra K (GraphLie K G)}

omit [Fintype G.edgeSet] [DecidableEq V] in
theorem ι_sq_mul (g : V ⊕ G.edgeSet) (w : ExteriorAlgebra K (GraphLie K G)) :
    ι K (basis K g) * (ι K (basis K g) * w) = 0 := by
  rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

omit [Fintype G.edgeSet] [DecidableEq V] in
theorem con_self (g : V ⊕ G.edgeSet) (w : ExteriorAlgebra K (GraphLie K G)) :
    con g (ι K (basis K g) * w) = w - ι K (basis K g) * con g w := by
  rw [con_ι_mul, coord_basis_self, one_smul]

omit [Fintype G.edgeSet] [DecidableEq V] in
theorem con_other {g h : V ⊕ G.edgeSet} (hgh : h ≠ g) (w : ExteriorAlgebra K (GraphLie K G)) :
    con g (ι K (basis K h) * w) = -(ι K (basis K h) * con g w) := by
  rw [con_ι_mul, coord_basis_ne hgh, zero_smul, zero_sub]

omit [Fintype G.edgeSet] in
theorem algebraMap_mem (c : K) : algebraMap K (ExteriorAlgebra K (GraphLie K G)) c ∈ piece K G 0 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp, by simp, by simp [mono]⟩)

/-- The empty graph. -/
noncomputable def pt : Model (K := K) (G := G) (Cx.pt : Cx K V) ∅ 0 where
  f := (Algebra.linearMap K (ExteriorAlgebra K (GraphLie K G)) : K →ₗ[K] _)
  inj m h := (ExteriorAlgebra.algebraMap_leftInverse (R := K) (GraphLie K G)).injective
    (h.trans (map_zero (algebraMap K (ExteriorAlgebra K (GraphLie K G)))).symm)
  ann v m := (map_zero (algebraMap K (ExteriorAlgebra K (GraphLie K G)))).trans (con_algebraMap (.inl v) (show K from m)).symm
  zero g _ m := con_algebraMap g (show K from m)
  d m := map_zero (algebraMap K (ExteriorAlgebra K (GraphLie K G)))
  W := by
    intro μ k m hm
    by_cases h : μ = 0 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := h
      exact algebraMap_mem (show K from m)
    · obtain rfl := Cx.pt_zero h hm
      have e : algebraMap K (ExteriorAlgebra K (GraphLie K G)) 0 ∈ piece K G μ k := by
        rw [map_zero]; exact Submodule.zero_mem _
      exact e
  mul g hg := (Set.notMem_empty g hg).elim
  one := ⟨(show (Cx.pt : Cx K V).M from (1 : K)), by simp [Cx.pt]; exact Submodule.mem_top,
    map_one (algebraMap K (ExteriorAlgebra K (GraphLie K G)))⟩
  anti e w := by simp

/-- Change of names. -/
def cast {S' : Set (V ⊕ G.edgeSet)} {D' : ExteriorAlgebra K (GraphLie K G) →ₗ[K] ExteriorAlgebra K (GraphLie K G)}
    (F : Model C S D) (hS : S = S') (hD : D = D') : Model C S' D' := hS ▸ hD ▸ F

/-- Adjoining a vertex. -/
noncomputable def addVertex (F : Model C S 0) {p : V} (hp : Sum.inl p ∉ S) :
    Model (C.addVertex p) (insert (Sum.inl p) S) 0 where
  f := F.f.coprod (LinearMap.mulLeft K (ι K (basis K (.inl p))) ∘ₗ F.f)
  inj := by
    rintro ⟨m, n⟩ h
    simp only [LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply] at h
    have h' := congrArg (con (.inl p)) h
    rw [map_add, F.zero _ hp, con_self, F.zero _ hp, mul_zero, sub_zero, zero_add, map_zero] at h'
    obtain rfl := F.inj _ h'
    rw [map_zero, mul_zero, add_zero] at h
    rw [F.inj _ h]; rfl
  ann := by
    rintro v ⟨m, n⟩
    by_cases h : v = p
    · subst h
      rw [Cx.addVertex_ann_self]
      simp [F.zero _ hp, con_self]
    · rw [Cx.addVertex_ann_ne _ _ _ _ h]
      have hne : (Sum.inl p : V ⊕ G.edgeSet) ≠ Sum.inl v := fun e => h (Sum.inl.inj e).symm
      simp [con_other hne, F.ann]
  zero := by
    rintro g hg ⟨m, n⟩
    rw [Set.mem_insert_iff, not_or] at hg
    simp [F.zero _ hg.2, con_other (Ne.symm hg.1)]
  d := by
    rintro ⟨m, n⟩
    have := F.d m
    have := F.d n
    simp_all
  W := by
    rintro μ k ⟨m, n⟩ ⟨hm, hn⟩
    refine Submodule.add_mem _ (F.W hm) ?_
    have := mul_piece (.inl p) (F.W hn)
    simpa [wt] using this
  mul := by
    rintro g hg μ k ⟨m, n⟩ ⟨hm, hn⟩
    rcases Set.mem_insert_iff.1 hg with rfl | hg
    · exact ⟨(0, m), ⟨Submodule.zero_mem _, by simpa [wt] using hm⟩, by simp [mul_add, ι_sq_mul]⟩
    · obtain ⟨m', h1, h2⟩ := F.mul g hg hm
      obtain ⟨n', h3, h4⟩ := F.mul g hg hn
      refine ⟨(m', -n'), ⟨h1, Submodule.neg_mem _ (Cx.mem_congr h3 (by abel) (by ring))⟩, ?_⟩
      simp [h2, h4, mul_add, ι_mul_swap (basis K g)]
  one := by
    obtain ⟨m, h1, h2⟩ := F.one
    exact ⟨(m, 0), ⟨h1, Submodule.zero_mem _⟩, by simp [h2]⟩
  anti := F.anti

/-- Adjoining an edge. -/
noncomputable def addEdge (F : Model C S D) {e : G.edgeSet} (he : Sum.inr e ∉ S) :
    Model (C.addEdge (ends e).1 (ends e).2) (insert (Sum.inr e) S) (dEdge e + D) where
  f := F.f.coprod (LinearMap.mulLeft K (ι K (basis K (.inr e))) ∘ₗ F.f)
  inj := by
    rintro ⟨m, n⟩ h
    simp only [LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply] at h
    have h' := congrArg (con (.inr e)) h
    rw [map_add, F.zero _ he, con_self, F.zero _ he, mul_zero, sub_zero, zero_add, map_zero] at h'
    obtain rfl := F.inj _ h'
    rw [map_zero, mul_zero, add_zero] at h
    rw [F.inj _ h]; rfl
  ann := by
    rintro v ⟨m, n⟩
    simp [con_other (show (Sum.inr e : V ⊕ G.edgeSet) ≠ Sum.inl v by simp), F.ann]
  zero := by
    rintro g hg ⟨m, n⟩
    rw [Set.mem_insert_iff, not_or] at hg
    simp [F.zero _ hg.2, con_other (Ne.symm hg.1)]
  d := by
    rintro ⟨m, n⟩
    simp [F.d, F.ann, F.anti, dEdge, con_other, ι_sq_mul, mul_add]
    abel
  W := by
    rintro μ k ⟨m, n⟩ ⟨hm, hn⟩
    refine Submodule.add_mem _ (F.W hm) ?_
    have := mul_piece (.inr e) (F.W hn)
    have e1 : μ - Pi.single (ends e).1 1 - Pi.single (ends e).2 1 + wt (.inr e) = μ := by rw [wt]; abel
    rw [e1, sub_add_cancel] at this
    exact this
  mul := by
    rintro g hg μ k ⟨m, n⟩ ⟨hm, hn⟩
    rcases Set.mem_insert_iff.1 hg with rfl | hg
    · refine ⟨(0, m), ⟨Submodule.zero_mem _, Cx.mem_congr hm ?_ (by ring)⟩, by simp [mul_add, ι_sq_mul]⟩
      rw [wt]; abel
    · obtain ⟨m', h1, h2⟩ := F.mul g hg hm
      obtain ⟨n', h3, h4⟩ := F.mul g hg hn
      refine ⟨(m', -n'), ⟨h1, Submodule.neg_mem _ (Cx.mem_congr h3 (by abel) (by ring))⟩, ?_⟩
      simp [h2, h4, mul_add, ι_mul_swap (basis K g)]
  one := by
    obtain ⟨m, h1, h2⟩ := F.one
    exact ⟨(m, 0), ⟨h1, Submodule.zero_mem _⟩, by simp [h2]⟩
  anti f w := by
    simp [F.anti, dEdge, con_other, ι_mul_swap (basis K (.inr e)) (basis K (.inr f)), mul_add]
    abel

omit [Fintype G.edgeSet] in
/-- A model with all generators hits every piece. -/
theorem surj (F : Model C Set.univ D) {ν : V → ℤ} {l : ℤ} {z : ExteriorAlgebra K (GraphLie K G)} (hz : z ∈ piece K G ν l) :
    ∃ m ∈ C.W ν l, F.f m = z := by
  induction hz using Submodule.span_induction with
  | mem w h =>
    obtain ⟨s, rfl, rfl, rfl⟩ := h
    induction s with
    | nil => simpa [mono] using F.one
    | cons g s ih =>
      obtain ⟨m, h1, h2⟩ := ih
      obtain ⟨m', h3, h4⟩ := F.mul g (Set.mem_univ g) h1
      refine ⟨m', Cx.mem_congr h3 ?_ ?_, by rw [h4, h2, mono_cons]⟩
      · rw [List.map_cons, List.sum_cons, add_comm]
      · rw [List.length_cons]; push_cast; rfl
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, h1, h2⟩ := ha
    obtain ⟨m', h3, h4⟩ := hb
    exact ⟨m + m', Submodule.add_mem _ h1 h3, by rw [map_add, h2, h4]⟩
  | smul c a _ ha =>
    obtain ⟨m, h1, h2⟩ := ha
    exact ⟨c • m, Submodule.smul_mem _ _ h1, by rw [map_smul, h2]⟩

omit [Fintype G.edgeSet] in
theorem injective (F : Model C S D) {a b : C.M} (h : F.f a = F.f b) : a = b :=
  sub_eq_zero.1 (F.inj _ (by rw [map_sub, h, sub_self]))

/-- A model with all generators computes the homology of the Lie algebra. -/
theorem exact_iff (F : Model C Set.univ (GraphLie.d (K := K) (G := G))) (μ : V → ℤ) (k : ℤ) :
    C.Exact μ k ↔ ∀ z ∈ piece K G μ k, GraphLie.d z = 0 → ∃ y ∈ piece K G μ (k + 1), GraphLie.d y = z := by
  constructor
  · intro H z hz dz
    obtain ⟨m, hm, rfl⟩ := F.surj hz
    obtain ⟨y, hy, rfl⟩ := H m hm (F.inj _ (by rw [F.d, dz]))
    exact ⟨F.f y, F.W hy, (F.d y).symm⟩
  · intro H m hm dm
    obtain ⟨y, hy, e⟩ := H (F.f m) (F.W hm) (by rw [← F.d, dm, map_zero])
    obtain ⟨y', hy', rfl⟩ := F.surj hy
    exact ⟨y', hy', F.injective (by rw [F.d, e])⟩

end Model

/-- The vertices in a list. -/
noncomputable def modelV : ∀ vs : List V, vs.Nodup → Model (K := K) (G := G) (Cx.gr Cx.pt vs []) {g | ∃ v ∈ vs, g = .inl v} 0
  | [], _ => Model.pt.cast (by simp) rfl
  | v :: vs, h => ((modelV vs (List.nodup_cons.1 h).2).addVertex (p := v) (by
      rintro ⟨w, hw, e⟩; exact (List.nodup_cons.1 h).1 (Sum.inl.inj e ▸ hw))).cast (by ext g; simp) rfl

/-- The vertices in a list and the edges in a list. -/
noncomputable def modelE (vs : List V) (hv : vs.Nodup) : ∀ es : List G.edgeSet, es.Nodup →
    Model (K := K) (G := G) (Cx.gr Cx.pt vs (es.map ends)) {g | (∃ v ∈ vs, g = .inl v) ∨ ∃ e ∈ es, g = .inr e}
      (es.map dEdge).sum
  | [], _ => (modelV vs hv).cast (by simp) (by simp)
  | e :: es, h => ((modelE vs hv es (List.nodup_cons.1 h).2).addEdge (e := e) (by
        rintro (⟨w, hw, h'⟩ | ⟨w, hw, h'⟩)
        · simp at h'
        · exact (List.nodup_cons.1 h).1 (Sum.inr.inj h' ▸ hw))).cast (by
      ext g
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp]
      exact or_left_comm) (by simp)

variable [Fintype V]

variable (K G) in
/-- The complex built step by step is a model of the exterior algebra. -/
theorem gcx_model : ∃ C : Cx K V, Cx.Eqv (Cx.gcx K G Finset.univ) C ∧
    Nonempty (Model C Set.univ (GraphLie.d (K := K) (G := G))) := by
  set vs := (Finset.univ : Finset V).toList
  set es := (Finset.univ : Finset G.edgeSet).toList
  have h1 : Cx.Eqv (Cx.gcx K G Finset.univ) (Cx.gr Cx.pt vs (es.map ends)) := by
    have hm : ((es.map ends).map fun e => s(e.1, e.2)) = es.map Subtype.val := by
      rw [List.map_map]; exact List.map_congr_left fun e _ => ends_spec e
    refine Cx.gcx_eqv (Finset.nodup_toList _) (by simp [vs]) ?_ ?_
    · rw [hm]; exact (Finset.nodup_toList _).map Subtype.val_injective
    · intro e; rw [hm]; simp [es]
  have hS : ({g | (∃ v ∈ vs, g = .inl v) ∨ ∃ e ∈ es, g = .inr e} : Set (V ⊕ G.edgeSet)) = Set.univ := by
    ext g; rcases g with v | e <;> simp [vs, es]
  have hD : (es.map dEdge).sum = GraphLie.d (K := K) (G := G) := by
    rw [GraphLie.d, ← Finset.sum_map_toList]
  exact ⟨_, h1, ⟨(modelE vs (Finset.nodup_toList _) es (Finset.nodup_toList _)).cast hS hD⟩⟩

theorem gcx_exact_iff (μ : V → ℤ) (k : ℤ) : (Cx.gcx K G Finset.univ).Exact μ k ↔
    ∀ z ∈ piece K G μ k, GraphLie.d z = 0 → ∃ y ∈ piece K G μ (k + 1), GraphLie.d y = z := by
  obtain ⟨C, h, ⟨F⟩⟩ := gcx_model K G
  rw [h.exact_iff, F.exact_iff]

/-- A graph is granular if and only if the complex built step by step is. -/
theorem isGranular_iff : IsGranular K G ↔ (Cx.gcx K G Finset.univ).Gran := by
  refine forall_congr' fun μ => exists_congr fun k₀ => forall_congr' fun k => imp_congr_right fun _ => ?_
  exact (gcx_exact_iff μ k).symm

end Granular
