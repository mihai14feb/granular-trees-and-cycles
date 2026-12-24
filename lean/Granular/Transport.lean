import Granular.DogBone
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Granular graphs and induced subgraphs

The complex of a graph does not depend on the names of the vertices, and an induced subgraph of a granular graph is
granular. `Gr K G` says that all weight pieces of the complex of the finite graph `G` have homology in at most one degree.
-/

namespace Granular
universe u v w
variable {K : Type u} {V : Type v} {V' : Type w} [Field K] [DecidableEq V] [DecidableEq V']
namespace Cx

/-- A weight, extended by zero along an injection. -/
noncomputable def ext (f : V ↪ V') (μ : V → ℤ) : V' → ℤ := Function.extend f μ 0

omit [DecidableEq V] [DecidableEq V'] in
theorem ext_apply (f : V ↪ V') (μ : V → ℤ) (v : V) : ext f μ (f v) = μ v := f.injective.extend_apply _ _ _
omit [DecidableEq V] [DecidableEq V'] in
theorem ext_out (f : V ↪ V') (μ : V → ℤ) {v : V'} (h : ∀ x, f x ≠ v) : ext f μ v = 0 := by
  rw [ext, Function.extend_apply' _ _ _ (by simpa using h)]; rfl

theorem ext_sub (f : V ↪ V') (μ : V → ℤ) (p : V) : ext f (μ - Pi.single p 1) = ext f μ - Pi.single (f p) 1 := by
  funext v
  by_cases h : ∃ x, f x = v
  · obtain ⟨x, rfl⟩ := h
    rw [ext_apply, Pi.sub_apply, Pi.sub_apply, ext_apply]
    by_cases hx : x = p
    · subst hx; simp
    · rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne fun e => hx (f.injective e)]
  · have h := not_exists.1 h
    rw [ext_out f _ h, Pi.sub_apply, ext_out f _ h, Pi.single_eq_of_ne (Ne.symm (h p)), sub_zero]

omit [DecidableEq V] [DecidableEq V'] in
theorem ext_restrict (f : V ↪ V') {ν : V' → ℤ} (h : ∀ v, (∀ x, f x ≠ v) → ν v = 0) : ext f (fun x => ν (f x)) = ν := by
  funext v
  by_cases hv : ∃ x, f x = v
  · obtain ⟨x, rfl⟩ := hv; exact ext_apply f _ x
  · have hv := not_exists.1 hv; rw [ext_out f _ hv, h v hv]

/-- `D` is the complex `C` with the vertices renamed by `f`. -/
structure Along (f : V ↪ V') (C : Cx K V) (D : Cx K V') where
  e : C.M ≃ₗ[K] D.M
  hd : ∀ m, e (C.d m) = D.d (e m)
  ha : ∀ v m, e (C.ann v m) = D.ann (f v) (e m)
  hW : ∀ μ k m, e m ∈ D.W (ext f μ) k ↔ m ∈ C.W μ k
  h0 : ∀ v, (∀ x, f x ≠ v) → D.Free v

namespace Along
variable {f : V ↪ V'} {C : Cx K V} {D : Cx K V'}

noncomputable def pt : Along f (Cx.pt : Cx K V) Cx.pt where
  e := LinearEquiv.refl K _
  hd _ := rfl
  ha _ _ := rfl
  hW μ k m := by
    have : ext f μ = 0 ↔ μ = 0 := by
      constructor
      · intro h; funext v; rw [← ext_apply f μ v, h]; rfl
      · rintro rfl; funext v
        by_cases hv : ∃ x, f x = v
        · obtain ⟨x, rfl⟩ := hv; rw [ext_apply]; rfl
        · rw [ext_out f _ (not_exists.1 hv)]; rfl
    by_cases h : μ = 0 ∧ k = 0
    · have h' : ext f μ = 0 ∧ k = 0 := ⟨this.2 h.1, h.2⟩
      simp only [Cx.pt]; rw [ite_eq_left h, ite_eq_left h']; exact iff_of_true Submodule.mem_top Submodule.mem_top
    · have h' : ¬ (ext f μ = 0 ∧ k = 0) := fun e => h ⟨this.1 e.1, e.2⟩
      simp only [Cx.pt]; rw [ite_eq_right h, ite_eq_right h']; exact Iff.rfl
  h0 v _ := free_pt v

def addVertex (F : Along f C D) (p : V) : Along f (C.addVertex p) (D.addVertex (f p)) where
  e := LinearEquiv.prodCongr F.e F.e
  hd := by rintro ⟨m, n⟩; change (_, _) = (_, _); simp [F.hd]
  ha := by
    rintro v ⟨m, n⟩
    by_cases h : v = p
    · subst h; change LinearEquiv.prodCongr F.e F.e _ = (D.addVertex (f v)).ann (f v) (F.e m, F.e n); simp
    · change LinearEquiv.prodCongr F.e F.e _ = (D.addVertex (f p)).ann (f v) (F.e m, F.e n)
      rw [addVertex_ann_ne _ _ _ _ h, addVertex_ann_ne _ _ _ _ fun e => h (f.injective e)]; simp [F.ha]
  hW μ k := by
    rintro ⟨m, n⟩
    refine and_congr (F.hW _ _ _) ?_
    rw [← ext_sub]; exact F.hW _ _ _
  h0 v h := (F.h0 v h).addVertex (Ne.symm (h p))

def addEdge (F : Along f C D) (a b : V) : Along f (C.addEdge a b) (D.addEdge (f a) (f b)) where
  e := LinearEquiv.prodCongr F.e F.e
  hd := by rintro ⟨m, n⟩; change (_, _) = (_, _); simp [F.hd, F.ha]
  ha := by rintro v ⟨m, n⟩; change (_, _) = (_, _); simp [F.ha]
  hW μ k := by
    rintro ⟨m, n⟩
    refine and_congr (F.hW _ _ _) ?_
    rw [← ext_sub, ← ext_sub]; exact F.hW _ _ _
  h0 v h := (F.h0 v h).addEdge (Ne.symm (h a)) (Ne.symm (h b))

theorem gr (vs : List V) : ∀ es : List (V × V),
    Nonempty (Along f (gr (Cx.pt : Cx K V) vs es) (gr (Cx.pt : Cx K V') (vs.map f) (es.map (Prod.map f f))))
  | [] => by
    induction vs with
    | nil => exact ⟨pt⟩
    | cons v vs ih => obtain ⟨F⟩ := ih; exact ⟨F.addVertex v⟩
  | e :: es => by obtain ⟨F⟩ := gr vs es; exact ⟨F.addEdge e.1 e.2⟩

theorem exact_iff (F : Along f C D) (μ : V → ℤ) (k : ℤ) : D.Exact (ext f μ) k ↔ C.Exact μ k := by
  constructor
  · intro H z hz dz
    obtain ⟨y, hy, e⟩ := H (F.e z) ((F.hW _ _ _).2 hz) (by rw [← F.hd, dz, map_zero])
    refine ⟨F.e.symm y, (F.hW _ _ _).1 (by simpa using hy), F.e.injective ?_⟩
    rw [F.hd]; simpa using e
  · intro H z hz dz
    obtain ⟨y, hy, e⟩ := H (F.e.symm z) ((F.hW _ _ _).1 (by simpa using hz))
      (F.e.injective (by rw [F.hd]; simpa using dz))
    exact ⟨F.e y, (F.hW _ _ _).2 hy, by rw [← F.hd, e]; simp⟩

end Along

/-- Pieces whose weight is nonzero at a vertex that does not occur are zero. -/
theorem Free.conc {C : Cx K V} {p : V} (h : C.Free p) {μ : V → ℤ} (hμ : μ p ≠ 0) : C.Conc μ :=
  ⟨0, fun _ _ z hz _ => ⟨0, Submodule.zero_mem _, by rw [map_zero, h.W0 hz hμ]⟩⟩

theorem Along.gran_iff {f : V ↪ V'} {C : Cx K V} {D : Cx K V'} (F : Along f C D) : C.Gran ↔ D.Gran := by
  constructor
  · intro H ν
    by_cases h : ∀ v, (∀ x, f x ≠ v) → ν v = 0
    · obtain ⟨κ, hκ⟩ := H fun x => ν (f x)
      refine ⟨κ, fun k hk => ?_⟩
      rw [← ext_restrict f h, F.exact_iff]; exact hκ k hk
    · push Not at h
      obtain ⟨v, h1, h2⟩ := h
      exact (F.h0 v h1).conc h2
  · intro H μ
    obtain ⟨κ, hκ⟩ := H (ext f μ)
    exact ⟨κ, fun k hk => (F.exact_iff μ k).1 (hκ k hk)⟩

variable {G : SimpleGraph V}

/-- Induced subgraphs of granular graphs are granular. -/
theorem gran_subset {A B : Finset V} (hBA : B ⊆ A) (H : (gcx K G A).Gran) : (gcx K G B).Gran := by
  intro μ
  by_cases h : ∀ x ∈ A \ B, μ x = 0
  · obtain ⟨κ, hκ⟩ := H μ
    refine ⟨κ, fun k hk => ?_⟩
    rw [← gcx_restrict (A \ B) h (by simp), Finset.union_sdiff_of_subset hBA]; exact hκ k hk
  · push Not at h
    obtain ⟨x, hx, hμ⟩ := h
    exact (gcx_free (Finset.mem_sdiff.1 hx).2).conc hμ

end Cx

/-- All weight pieces of the complex of the finite graph `G` have homology in at most one degree. -/
def Gr (K : Type u) [Field K] [Fintype V] (G : SimpleGraph V) : Prop := (Cx.gcx K G Finset.univ).Gran

open Cx

theorem gran_image {H : SimpleGraph V} {G : SimpleGraph V'} [Fintype V] (f : H ↪g G) :
    (gcx K G (Finset.univ.map f.toEmbedding)).Gran ↔ Gr K H := by
  obtain ⟨F⟩ := Along.gr (K := K) (f := f.toEmbedding) (Finset.univ : Finset V).toList (edgesIn H Finset.univ)
  refine Iff.trans (Eqv.gran_iff ?_) F.gran_iff.symm
  have h2 : ((edgesIn H Finset.univ).map (Prod.map f.toEmbedding f.toEmbedding)).map (fun e => s(e.1, e.2)) =
      ((edgesIn H Finset.univ).map fun e => s(e.1, e.2)).map (Sym2.map f) := by
    simp only [List.map_map]; rfl
  refine gcx_eqv ((Finset.nodup_toList _).map f.injective) (by simp) ?_ fun e => ?_
  · rw [h2]; exact (nodup_edgesIn _ _).map (Sym2.map.injective f.injective)
  · rw [h2, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      induction e with
      | _ a b =>
        have := ((mem_edgesIn _ _).1 he).1
        refine ⟨f.map_rel_iff.2 this, fun x hx => ?_⟩
        rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp
    · rintro ⟨h1, h3⟩
      induction e with
      | _ a b =>
        obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 (h3 a (by simp))
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 (h3 b (by simp))
        exact ⟨s(x, y), (mem_edgesIn _ _).2 ⟨f.map_rel_iff.1 h1, by simp⟩, rfl⟩

/-- Graphs that embed into a granular graph as an induced subgraph are granular. -/
theorem Gr.of_embedding [Fintype V] [Fintype V'] {H : SimpleGraph V} {G : SimpleGraph V'} (h : Gr K G) (f : H ↪g G) :
    Gr K H := (gran_image f).1 (gran_subset (Finset.subset_univ _) h)

theorem Gr.iso [Fintype V] [Fintype V'] {H : SimpleGraph V} {G : SimpleGraph V'} (f : H ≃g G) : Gr K H ↔ Gr K G :=
  ⟨fun h => h.of_embedding f.symm.toEmbedding, fun h => h.of_embedding f.toEmbedding⟩

end Granular
