import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Complexes with contraction operators

`Cx K V` is a `K`-module with a differential `d`, contraction operators `ann v` (one for each vertex `v`), and a family of
submodules `W μ k` (weight `μ`, degree `k`). Two operations build the complex of a graph letter by letter:

* `addVertex p` adjoins the exterior variable `x_p`;
* `addEdge u v` adjoins the exterior variable `y_{uv}` and the term `y_{uv} ∧ ι_u ι_v` of the differential.

An element of the new module is a pair `(m₀, m₁)`, which stands for `m₀ + ℓ ∧ m₁`, where `ℓ` is the new letter.
-/

namespace Granular

universe u v

/-- A complex with contraction operators and a grading by weight and degree. -/
structure Cx (K : Type u) (V : Type v) [Field K] [DecidableEq V] where
  M : Type u
  [acg : AddCommGroup M]
  [mod : Module K M]
  d : M →ₗ[K] M
  ann : V → M →ₗ[K] M
  W : (V → ℤ) → ℤ → Submodule K M
  dd : ∀ m, d (d m) = 0
  da : ∀ v m, d (ann v m) = - ann v (d m)
  aa : ∀ u v m, ann u (ann v m) = - ann v (ann u m)
  a2 : ∀ v m, ann v (ann v m) = 0
  dW : ∀ {μ k m}, m ∈ W μ k → d m ∈ W μ (k - 1)
  aW : ∀ {μ k m} (v), m ∈ W μ k → ann v m ∈ W (μ - Pi.single v 1) (k - 1)

attribute [instance] Cx.acg Cx.mod

variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]

namespace Cx

open Classical in
/-- The complex of the empty graph. -/
noncomputable def pt : Cx K V where
  M := K
  d := 0
  ann _ := 0
  W μ k := if μ = 0 ∧ k = 0 then ⊤ else ⊥
  dd := by simp
  da := by simp
  aa := by simp
  a2 := by simp
  dW := by simp
  aW := by simp

/-- Adjoin the exterior variable `x_p` of a new vertex. -/
@[reducible] def addVertex (p : V) (C : Cx K V) : Cx K V where
  M := C.M × C.M
  d := LinearMap.prodMap C.d (-C.d)
  ann v := if v = p then LinearMap.prod (LinearMap.snd K C.M C.M) 0 else LinearMap.prodMap (C.ann v) (-C.ann v)
  W μ k := (C.W μ k).prod (C.W (μ - Pi.single p 1) (k - 1))
  dd := by rintro ⟨m, n⟩; simp [C.dd]
  da := by
    rintro v ⟨m, n⟩
    by_cases h : v = p <;> simp [h, C.da]
  aa := by
    rintro u v ⟨m, n⟩
    by_cases h : u = p <;> by_cases h' : v = p <;> simp [h, h']
    exact ⟨C.aa u v m, C.aa u v n⟩
  a2 := by
    rintro v ⟨m, n⟩
    by_cases h : v = p <;> simp [h, C.a2]
  dW := by
    rintro μ k ⟨m, n⟩ ⟨hm, hn⟩
    exact ⟨C.dW hm, (Submodule.neg_mem _ (C.dW hn))⟩
  aW := by
    rintro μ k ⟨m, n⟩ v ⟨hm, hn⟩
    by_cases h : v = p
    · subst h; simpa using hn
    · simp only [h, ite_false]
      refine ⟨C.aW v hm, Submodule.neg_mem _ ?_⟩
      rw [sub_right_comm]; exact C.aW v hn

/-- Adjoin the exterior variable `y_{uv}` of a new edge, together with its term of the differential. -/
@[reducible] def addEdge (u v : V) (C : Cx K V) : Cx K V where
  M := C.M × C.M
  d := LinearMap.prod (C.d ∘ₗ LinearMap.fst K C.M C.M)
    (-(C.d ∘ₗ LinearMap.snd K C.M C.M) + C.ann u ∘ₗ C.ann v ∘ₗ LinearMap.fst K C.M C.M)
  ann w := LinearMap.prodMap (C.ann w) (-C.ann w)
  W μ k := (C.W μ k).prod (C.W (μ - Pi.single u 1 - Pi.single v 1) (k - 1))
  dd := by rintro ⟨m, n⟩; simp [C.dd, C.da]
  da := by
    rintro w ⟨m, n⟩
    change (C.d (C.ann w m), -(C.d (-(C.ann w n))) + C.ann u (C.ann v (C.ann w m)))
      = (-(C.ann w (C.d m)), -(-(C.ann w (-(C.d n) + C.ann u (C.ann v m)))))
    have h : C.ann u (C.ann v (C.ann w m)) = C.ann w (C.ann u (C.ann v m)) := by
      rw [C.aa v w m, map_neg, C.aa u w (C.ann v m), neg_neg]
    rw [h, C.da]; simp [C.da]
  aa := by rintro a b ⟨m, n⟩; simp [C.aa a b]
  a2 := by rintro w ⟨m, n⟩; simp [C.a2]
  dW := by
    rintro μ k ⟨m, n⟩ ⟨hm, hn⟩
    refine ⟨C.dW hm, Submodule.add_mem _ (Submodule.neg_mem _ (C.dW hn)) ?_⟩
    have := C.aW u (C.aW v hm)
    rwa [sub_right_comm] at this
  aW := by
    rintro μ k ⟨m, n⟩ w ⟨hm, hn⟩
    refine ⟨C.aW w hm, Submodule.neg_mem _ ?_⟩
    have := C.aW w hn
    rwa [sub_right_comm _ (Pi.single v 1), sub_right_comm _ (Pi.single u 1)] at this

section simp_lemmas
variable (C : Cx K V) (p a b : V) (m n : C.M) (μ : V → ℤ) (k : ℤ)

@[simp] theorem addVertex_d : (C.addVertex p).d (m, n) = (C.d m, -C.d n) := rfl
@[simp] theorem addVertex_ann_self : (C.addVertex p).ann p (m, n) = (n, 0) := by simp [addVertex]
theorem addVertex_ann_ne {v : V} (h : v ≠ p) : (C.addVertex p).ann v (m, n) = (C.ann v m, -C.ann v n) := by
  simp [addVertex, h]
theorem addVertex_mem : ((m, n) : C.M × C.M) ∈ (C.addVertex p).W μ k ↔
    m ∈ C.W μ k ∧ n ∈ C.W (μ - Pi.single p 1) (k - 1) := Iff.rfl
@[simp] theorem addEdge_d : (C.addEdge a b).d (m, n) = (C.d m, -C.d n + C.ann a (C.ann b m)) := rfl
@[simp] theorem addEdge_ann (v : V) : (C.addEdge a b).ann v (m, n) = (C.ann v m, -C.ann v n) := rfl
theorem addEdge_mem : ((m, n) : C.M × C.M) ∈ (C.addEdge a b).W μ k ↔
    m ∈ C.W μ k ∧ n ∈ C.W (μ - Pi.single a 1 - Pi.single b 1) (k - 1) := Iff.rfl
end simp_lemmas

theorem mem_congr {C : Cx K V} {μ ν k l m} (h : m ∈ C.W μ k) (e : μ = ν) (e' : k = l) : m ∈ C.W ν l := by
  subst e e'; exact h

/-- The vertex `p` does not occur in the complex: it has no contraction operator, and every homogeneous element has
weight `0` at `p`. -/
structure Free (p : V) (C : Cx K V) : Prop where
  ann0 : ∀ m, C.ann p m = 0
  W0 : ∀ {μ k m}, m ∈ C.W μ k → μ p ≠ 0 → m = 0

/-- The homology of the piece of weight `μ` vanishes in degree `k`: every cycle is a boundary. -/
def Exact (C : Cx K V) (μ : V → ℤ) (k : ℤ) : Prop :=
  ∀ z ∈ C.W μ k, C.d z = 0 → ∃ y ∈ C.W μ (k + 1), C.d y = z

/-- The homology of the piece of weight `μ` lives in degree `k₀` at most. -/
def At (C : Cx K V) (μ : V → ℤ) (k₀ : ℤ) : Prop := ∀ k, k ≠ k₀ → C.Exact μ k

/-- The homology of the piece of weight `μ` lives in one degree. -/
def Conc (C : Cx K V) (μ : V → ℤ) : Prop := ∃ k₀, C.At μ k₀

/-- All weight pieces have homology in at most one degree. -/
def Gran (C : Cx K V) : Prop := ∀ μ, C.Conc μ

/-- Isomorphisms that respect all the structure. -/
structure Iso (C D : Cx K V) where
  e : C.M ≃ₗ[K] D.M
  hd : ∀ m, e (C.d m) = D.d (e m)
  ha : ∀ v m, e (C.ann v m) = D.ann v (e m)
  hW : ∀ μ k m, e m ∈ D.W μ k ↔ m ∈ C.W μ k

namespace Iso
variable {C D E : Cx K V}

def refl (C : Cx K V) : Iso C C := ⟨LinearEquiv.refl K _, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩

def symm (f : Iso C D) : Iso D C where
  e := f.e.symm
  hd m := by apply f.e.injective; simp [f.hd]
  ha v m := by apply f.e.injective; simp [f.ha]
  hW μ k m := by rw [← f.hW]; simp

def trans (f : Iso C D) (g : Iso D E) : Iso C E where
  e := f.e.trans g.e
  hd m := by simp [f.hd, g.hd]
  ha v m := by simp [f.ha, g.ha]
  hW μ k m := by simp [f.hW, g.hW]

theorem exact (f : Iso C D) {μ k} (h : D.Exact μ k) : C.Exact μ k := by
  intro z hz hdz
  obtain ⟨y, hy, hdy⟩ := h (f.e z) ((f.hW _ _ _).2 hz) (by rw [← f.hd, hdz, map_zero])
  refine ⟨f.e.symm y, (f.symm.hW _ _ _).2 hy, f.e.injective ?_⟩
  rw [f.hd]; simpa using hdy

theorem exact_iff (f : Iso C D) {μ k} : C.Exact μ k ↔ D.Exact μ k := ⟨f.symm.exact, f.exact⟩
theorem at_iff (f : Iso C D) {μ k} : C.At μ k ↔ D.At μ k := by simp only [At, f.exact_iff]
theorem conc_iff (f : Iso C D) {μ} : C.Conc μ ↔ D.Conc μ := by simp only [Conc, f.at_iff]
theorem gran_iff (f : Iso C D) : C.Gran ↔ D.Gran := by simp only [Gran, f.conc_iff]

def addVertex (p : V) (f : Iso C D) : Iso (C.addVertex p) (D.addVertex p) where
  e := LinearEquiv.prodCongr f.e f.e
  hd := by rintro ⟨m, n⟩; change (_, _) = (_, _); simp [f.hd]
  ha := by
    rintro v ⟨m, n⟩
    by_cases h : v = p
    · subst h; change LinearEquiv.prodCongr f.e f.e _ = (D.addVertex v).ann v (f.e m, f.e n); simp
    · change LinearEquiv.prodCongr f.e f.e _ = (D.addVertex p).ann v (f.e m, f.e n)
      rw [addVertex_ann_ne _ _ _ _ h, addVertex_ann_ne _ _ _ _ h]; simp [f.ha]
  hW μ k := by rintro ⟨m, n⟩; exact and_congr (f.hW _ _ _) (f.hW _ _ _)

def addEdge (a b : V) (f : Iso C D) : Iso (C.addEdge a b) (D.addEdge a b) where
  e := LinearEquiv.prodCongr f.e f.e
  hd := by rintro ⟨m, n⟩; change (_, _) = (_, _); simp [f.hd, f.ha]
  ha := by rintro v ⟨m, n⟩; change (_, _) = (_, _); simp [f.ha]
  hW μ k := by rintro ⟨m, n⟩; exact and_congr (f.hW _ _ _) (f.hW _ _ _)

end Iso

/-- The sign-twisted exchange of the two middle components. -/
def swapEquiv (K M : Type*) [Field K] [AddCommGroup M] [Module K M] : ((M × M) × (M × M)) ≃ₗ[K] ((M × M) × (M × M)) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, -x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, -x.2.2))
  map_add' x y := by simp [add_comm]
  map_smul' c x := by simp
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem swapEquiv_apply (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (a b c d : M) :
    swapEquiv K M ((a, b), (c, d)) = ((a, c), (b, -d)) := rfl

def swapVV (C : Cx K V) {p q : V} (h : p ≠ q) : Iso ((C.addVertex q).addVertex p) ((C.addVertex p).addVertex q) where
  e := swapEquiv K C.M
  hd := by rintro ⟨⟨a, b⟩, c, d⟩; change ((_, _), (_, _)) = ((_, _), (_, _)); simp
  ha := by
    rintro v ⟨⟨a, b⟩, c, d⟩
    change _ = ((C.addVertex p).addVertex q).ann v ((a, c), (b, -d))
    by_cases h1 : v = p
    · subst h1
      rw [addVertex_ann_self, addVertex_ann_ne _ _ _ _ h, addVertex_ann_self, addVertex_ann_self]
      change ((_, _), (_, _)) = ((_, _), (_, _)); simp
    · by_cases h2 : v = q
      · subst h2
        rw [addVertex_ann_self, addVertex_ann_ne _ _ _ _ h1, addVertex_ann_self, addVertex_ann_self]
        change ((_, _), (_, _)) = ((_, _), (_, _)); simp
      · rw [addVertex_ann_ne _ _ _ _ h1, addVertex_ann_ne _ _ _ _ h2, addVertex_ann_ne _ _ _ _ h2, addVertex_ann_ne _ _ _ _ h2,
          addVertex_ann_ne _ _ _ _ h1, addVertex_ann_ne _ _ _ _ h1]
        change ((_, _), (_, _)) = ((_, _), (_, _)); simp
  hW := by
    rintro μ k ⟨⟨a, b⟩, c, d⟩
    change ((a, c), (b, -d)) ∈ _ ↔ _
    simp only [Submodule.mem_prod, Submodule.neg_mem_iff, sub_right_comm μ (Pi.single q 1)]
    tauto

def swapEE (C : Cx K V) (a b a' b' : V) : Iso ((C.addEdge a b).addEdge a' b') ((C.addEdge a' b').addEdge a b) where
  e := swapEquiv K C.M
  hd := by
    rintro ⟨⟨m, n⟩, r, s⟩; change ((_, _), (_, _)) = ((_, _), (_, _)); simp
    abel
  ha := by rintro v ⟨⟨m, n⟩, r, s⟩; change ((_, _), (_, _)) = ((_, _), (_, _)); simp
  hW := by
    rintro μ k ⟨⟨m, n⟩, r, s⟩
    change ((m, r), (n, -s)) ∈ _ ↔ _
    simp only [Submodule.mem_prod, Submodule.neg_mem_iff]
    rw [show μ - Pi.single a' 1 - Pi.single b' 1 - Pi.single a 1 - Pi.single b 1
      = μ - Pi.single a 1 - Pi.single b 1 - Pi.single a' 1 - Pi.single b' 1 by abel]
    tauto

def swapVE (C : Cx K V) {p a b : V} (ha : a ≠ p) (hb : b ≠ p) :
    Iso ((C.addEdge a b).addVertex p) ((C.addVertex p).addEdge a b) where
  e := swapEquiv K C.M
  hd := by
    rintro ⟨⟨m, n⟩, r, s⟩
    change ((_, _), (_, _)) = ((C.addVertex p).addEdge a b).d ((m, r), (n, -s))
    rw [addEdge_d, addVertex_ann_ne _ _ _ _ hb, addVertex_ann_ne _ _ _ _ ha]; simp
  ha := by
    rintro v ⟨⟨m, n⟩, r, s⟩
    change _ = ((C.addVertex p).addEdge a b).ann v ((m, r), (n, -s))
    rw [addEdge_ann]
    by_cases h : v = p
    · subst h; change ((_, _), (_, _)) = ((_, _), (_, _)); simp
    · rw [addVertex_ann_ne _ _ _ _ h, addVertex_ann_ne _ _ _ _ h, addVertex_ann_ne _ _ _ _ h]
      change ((_, _), (_, _)) = ((_, _), (_, _)); simp
  hW := by
    rintro μ k ⟨⟨m, n⟩, r, s⟩
    change ((m, r), (n, -s)) ∈ _ ↔ _
    simp only [Submodule.mem_prod, Submodule.neg_mem_iff]
    rw [show μ - Pi.single p 1 - Pi.single a 1 - Pi.single b 1 = μ - Pi.single a 1 - Pi.single b 1 - Pi.single p 1 by abel]
    tauto

/-- The orientation of an edge does not matter. -/
def flipE (C : Cx K V) (a b : V) : Iso (C.addEdge a b) (C.addEdge b a) where
  e := LinearEquiv.prodCongr (LinearEquiv.refl K _) (LinearEquiv.neg K)
  hd := by rintro ⟨m, n⟩; change (_, _) = (_, _); simp [C.aa a b, add_comm]
  ha := by rintro v ⟨m, n⟩; change (_, _) = (_, _); simp
  hW := by
    rintro μ k ⟨m, n⟩; change (m, -n) ∈ _ ↔ _
    simp only [Submodule.mem_prod, Submodule.neg_mem_iff, sub_right_comm μ (Pi.single a 1)]

end Cx
end Granular
