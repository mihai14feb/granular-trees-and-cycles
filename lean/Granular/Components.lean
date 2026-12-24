import Granular.Forest
import Granular.Necessity
import Granular.Transport
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Disjoint unions

A graph is granular if and only if all its components are. Let `X` be a complex whose piece of weight `ξ` has homology only in the
degree `κ`, and let `H` be a space of representatives of this homology. Then `H` with the zero differential is a subcomplex with
the same homology, and this stays true if the letters of a disjoint graph are added to both. Adding these letters to `H` gives
copies of the complex of the disjoint graph.
-/

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]

/-- A vertex or an edge. -/
inductive Let (V : Type v)
  | v (p : V) : Let V
  | e (a b : V) : Let V

/-- All vertices of the letter lie in `B`. -/
def Let.In (B : V → Prop) : Let V → Prop
  | .v p => B p
  | .e a b => B a ∧ B b

namespace Cx

/-- The complex `X` with additional letters. -/
def bld (X : Cx K V) : List (Let V) → Cx K V
  | [] => X
  | .v p :: L => (bld X L).addVertex p
  | .e a b :: L => (bld X L).addEdge a b

theorem gr_eq_bld (X : Cx K V) (vs : List V) (es : List (V × V)) : gr X vs es = bld X (es.map (fun e => .e e.1 e.2) ++ vs.map .v) := by
  have h1 : bld X (vs.map .v) = gr X vs [] := by
    induction vs with
    | nil => rfl
    | cons p vs ih => exact congrArg (addVertex p) ih
  induction es with
  | nil => exact h1.symm
  | cons e es ih => exact congrArg (addEdge e.1 e.2) ih

variable {X Y : Cx K V}

/-- A linear map on the coefficients. -/
def lift (f : X.M →ₗ[K] Y.M) : ∀ L : List (Let V), (bld X L).M →ₗ[K] (bld Y L).M
  | [] => f
  | .v _ :: L => LinearMap.prodMap (lift f L) (lift f L)
  | .e _ _ :: L => LinearMap.prodMap (lift f L) (lift f L)

/-- The map `f` is a map of complexes that changes the weight by `σ` and the degree by `s`. Only the contractions with vertices in
`B` matter. -/
structure IsMap (B : V → Prop) (σ : V → ℤ) (s : ℤ) (f : X.M →ₗ[K] Y.M) : Prop where
  hd : ∀ x, f (X.d x) = Y.d (f x)
  ha : ∀ v, B v → ∀ x, f (X.ann v x) = Y.ann v (f x)
  hW : ∀ {μ k x}, x ∈ X.W μ k → f x ∈ Y.W (μ - σ) (k - s)

theorem IsMap.lift {B : V → Prop} {σ : V → ℤ} {s : ℤ} {f : X.M →ₗ[K] Y.M} (h : IsMap B σ s f) :
    ∀ L : List (Let V), (∀ l ∈ L, l.In B) → IsMap (X := bld X L) (Y := bld Y L) B σ s (lift f L)
  | [], _ => h
  | .v p :: L, hL => by
    have ih := IsMap.lift h L fun l hl => hL l (by simp [hl])
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨m, n⟩
      refine Prod.ext (ih.hd m) ?_
      change Cx.lift f L (-(bld X L).d n) = -(bld Y L).d (Cx.lift f L n)
      rw [map_neg, ih.hd]
    · rintro v hv ⟨m, n⟩
      change LinearMap.prodMap _ _ (((bld X L).addVertex p).ann v (m, n)) = ((bld Y L).addVertex p).ann v (_, _)
      by_cases e : v = p
      · subst e; rw [addVertex_ann_self, addVertex_ann_self]; simp
      · rw [addVertex_ann_ne _ _ _ _ e, addVertex_ann_ne _ _ _ _ e]; simp [ih.ha v hv]
    · rintro μ k ⟨m, n⟩ hx
      exact ⟨ih.hW hx.1, mem_congr (ih.hW hx.2) (by abel) (by ring)⟩
  | .e a b :: L, hL => by
    have ih := IsMap.lift h L fun l hl => hL l (by simp [hl])
    have hab : B a ∧ B b := hL (.e a b) (by simp)
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨m, n⟩
      refine Prod.ext (ih.hd m) ?_
      change Cx.lift f L (-(bld X L).d n + (bld X L).ann a ((bld X L).ann b m)) = _
      rw [map_add, map_neg, ih.hd, ih.ha a hab.1, ih.ha b hab.2]; rfl
    · rintro v hv ⟨m, n⟩
      refine Prod.ext (ih.ha v hv m) ?_
      change Cx.lift f L (-(bld X L).ann v n) = -(bld Y L).ann v (Cx.lift f L n)
      rw [map_neg, ih.ha v hv]
    · rintro μ k ⟨m, n⟩ hx
      exact ⟨ih.hW hx.1, mem_congr (ih.hW hx.2) (by abel) (by ring)⟩

/-- The cone of `f` is exact in the weight `μ`. -/
def ConeEx (f : X.M →ₗ[K] Y.M) (μ : V → ℤ) : Prop := ∀ k, ∀ x ∈ X.W μ (k - 1), ∀ y ∈ Y.W μ k, X.d x = 0 → Y.d y = f x →
  ∃ x' ∈ X.W μ k, ∃ y' ∈ Y.W μ (k + 1), X.d x' = x ∧ y = f x' + Y.d y'

theorem ConeEx.lift {B : V → Prop} {f : X.M →ₗ[K] Y.M} (h : IsMap B 0 0 f) {ξ : V → ℤ}
    (H : ∀ μ : V → ℤ, (∀ v, ¬ B v → μ v = ξ v) → ConeEx f μ) : ∀ L : List (Let V), (∀ l ∈ L, l.In B) →
    ∀ μ : V → ℤ, (∀ v, ¬ B v → μ v = ξ v) → ConeEx (X := bld X L) (Y := bld Y L) (lift f L) μ
  | [], _ => H
  | .v p :: L, hL => by
    intro μ hμ k
    have ih := ConeEx.lift h H L fun l hl => hL l (by simp [hl])
    have hp : B p := hL (.v p) (by simp)
    have hμ' : ∀ v, ¬ B v → (μ - Pi.single p 1 : V → ℤ) v = ξ v := fun v hv => by
      have h1 : v ≠ p := by rintro rfl; exact hv hp
      rw [Pi.sub_apply, Pi.single_eq_of_ne h1, sub_zero, hμ v hv]
    rintro ⟨x₀, x₁⟩ hx ⟨y₀, y₁⟩ hy dx dy
    have dx0 : (bld X L).d x₀ = 0 := congrArg Prod.fst dx
    have dx1 : -(bld X L).d x₁ = 0 := congrArg Prod.snd dx
    have dy0 : (bld Y L).d y₀ = Cx.lift f L x₀ := congrArg Prod.fst dy
    have dy1 : -(bld Y L).d y₁ = Cx.lift f L x₁ := congrArg Prod.snd dy
    obtain ⟨x₀', hx0, y₀', hy0, e1, e2⟩ := ih μ hμ k x₀ hx.1 y₀ hy.1 dx0 dy0
    obtain ⟨x₁', hx1, y₁', hy1, e3, e4⟩ := ih _ hμ' (k - 1) (-x₁) (Submodule.neg_mem _ hx.2) y₁ hy.2
      (by rw [map_neg, dx1]) (by rw [map_neg, ← dy1, neg_neg])
    refine ⟨(x₀', x₁'), ⟨hx0, hx1⟩, (y₀', -y₁'), ⟨hy0, Submodule.neg_mem _ (mem_congr hy1 rfl (by ring))⟩, ?_, ?_⟩
    · refine Prod.ext e1 ?_
      change -(bld X L).d x₁' = x₁
      rw [e3, neg_neg]
    · refine Prod.ext e2 ?_
      change y₁ = Cx.lift f L x₁' + -(bld Y L).d (-y₁')
      rw [map_neg, neg_neg, e4]
  | .e a b :: L, hL => by
    intro μ hμ k
    have hL' : ∀ l ∈ L, l.In B := fun l hl => hL l (by simp [hl])
    have ih := ConeEx.lift h H L hL'
    have hab : B a ∧ B b := hL (.e a b) (by simp)
    have hf := h.lift L hL'
    have hμ' : ∀ v, ¬ B v → (μ - Pi.single a 1 - Pi.single b 1 : V → ℤ) v = ξ v := fun v hv => by
      have h1 : v ≠ a := by rintro rfl; exact hv hab.1
      have h2 : v ≠ b := by rintro rfl; exact hv hab.2
      rw [Pi.sub_apply, Pi.sub_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, sub_zero, sub_zero, hμ v hv]
    -- the operator of the edge
    have th : ∀ (Z : Cx K V) z, Z.d (Z.ann a (Z.ann b z)) = Z.ann a (Z.ann b (Z.d z)) := fun Z z => by
      rw [Z.da, Z.da, map_neg, neg_neg]
    have thW : ∀ (Z : Cx K V) {z μ k}, z ∈ Z.W μ k → Z.ann a (Z.ann b z) ∈ Z.W (μ - Pi.single a 1 - Pi.single b 1) (k - 2) :=
      fun Z z μ k hz => mem_congr (Z.aW a (Z.aW b hz)) (by abel) (by ring)
    rintro ⟨x₀, x₁⟩ hx ⟨y₀, y₁⟩ hy dx dy
    have dx0 : (bld X L).d x₀ = 0 := congrArg Prod.fst dx
    have dx1 : -(bld X L).d x₁ + (bld X L).ann a ((bld X L).ann b x₀) = 0 := congrArg Prod.snd dx
    have dy0 : (bld Y L).d y₀ = Cx.lift f L x₀ := congrArg Prod.fst dy
    have dy1 : -(bld Y L).d y₁ + (bld Y L).ann a ((bld Y L).ann b y₀) = Cx.lift f L x₁ := congrArg Prod.snd dy
    obtain ⟨x₀', hx0, y₀', hy0, e1, e2⟩ := ih μ hμ k x₀ hx.1 y₀ hy.1 dx0 dy0
    obtain ⟨x₁', hx1, y₁', hy1, e3, e4⟩ := ih _ hμ' (k - 1) ((bld X L).ann a ((bld X L).ann b x₀') - x₁)
      (Submodule.sub_mem _ (mem_congr (thW _ hx0) rfl (by ring)) hx.2) (y₁ - (bld Y L).ann a ((bld Y L).ann b y₀'))
      (Submodule.sub_mem _ hy.2 (mem_congr (thW _ hy0) rfl (by ring)))
      (by rw [map_sub, th, e1]; rw [← neg_add_eq_sub]; exact dx1)
      (by
        rw [map_sub, th, map_sub, hf.ha a hab.1, hf.ha b hab.2, ← dy1, e2]
        simp only [map_add]; abel)
    refine ⟨(x₀', x₁'), ⟨hx0, hx1⟩, (y₀', -y₁'), ⟨hy0, Submodule.neg_mem _ (mem_congr hy1 rfl (by ring))⟩, ?_, ?_⟩
    · refine Prod.ext e1 ?_
      change -(bld X L).d x₁' + (bld X L).ann a ((bld X L).ann b x₀') = x₁
      rw [e3, neg_sub, sub_add_cancel]
    · refine Prod.ext e2 ?_
      change y₁ = Cx.lift f L x₁' + (-(bld Y L).d (-y₁') + (bld Y L).ann a ((bld Y L).ann b y₀'))
      rw [map_neg, neg_neg, ← add_assoc, ← e4, sub_add_cancel]

open Classical in
/-- The space `H` in the weight `ξ` and the degree `κ`, with zero operators. -/
noncomputable def one (H : Type u) [AddCommGroup H] [Module K H] (ξ : V → ℤ) (κ : ℤ) : Cx K V where
  M := H
  d := 0
  ann _ := 0
  W μ k := if μ = ξ ∧ k = κ then ⊤ else ⊥
  dd := by simp
  da := by simp
  aa := by simp
  a2 := by simp
  dW := by simp
  aW := by simp

theorem one_mem {H : Type u} [AddCommGroup H] [Module K H] {ξ : V → ℤ} {κ : ℤ} {μ : V → ℤ} {k : ℤ}
    {x : (one (K := K) H ξ κ).M} :
    x ∈ (one (K := K) H ξ κ).W μ k ↔ x = 0 ∨ μ = ξ ∧ k = κ := by
  classical
  simp only [one]
  by_cases h : μ = ξ ∧ k = κ
  · rw [ite_eq_left h]; exact iff_of_true Submodule.mem_top (Or.inr h)
  · rw [ite_eq_right h]; exact (Submodule.mem_bot K).trans (or_iff_left h).symm

theorem lin0 (f : X.M →ₗ[K] Y.M) : f 0 = 0 := map_zero f

section coordinates
variable {H : Type u} [AddCommGroup H] [Module K H] {ξ : V → ℤ} {κ : ℤ} {ι : Type*} (b : Module.Basis ι K H)

theorem mem_pt {μ : V → ℤ} {k : ℤ} {x : (pt : Cx K V).M} : x ∈ (pt : Cx K V).W μ k ↔ x = 0 ∨ μ = 0 ∧ k = 0 := by
  classical
  simp only [pt]
  by_cases h : μ = 0 ∧ k = 0
  · rw [ite_eq_left h]; exact iff_of_true Submodule.mem_top (Or.inr h)
  · rw [ite_eq_right h]; exact (Submodule.mem_bot K).trans (or_iff_left h).symm

/-- A coordinate. -/
noncomputable def cmap (ξ : V → ℤ) (κ : ℤ) (i : ι) : (one (K := K) H ξ κ).M →ₗ[K] (pt : Cx K V).M := b.coord i

/-- The multiples of a basis vector. -/
noncomputable def vmap (ξ : V → ℤ) (κ : ℤ) (i : ι) : (pt : Cx K V).M →ₗ[K] (one (K := K) H ξ κ).M :=
  LinearMap.toSpanSingleton K H (b i)

theorem coord_isMap (i : ι) : IsMap (fun _ => True) ξ κ (cmap b ξ κ i) where
  hd _ := lin0 _
  ha _ _ _ := lin0 _
  hW {μ k x} h := by
    rcases one_mem.1 h with h | ⟨rfl, rfl⟩
    · subst h; exact (lin0 (cmap b ξ κ i)).symm ▸ Submodule.zero_mem _
    · exact mem_pt.2 (Or.inr ⟨sub_self _, sub_self _⟩)

theorem vec_isMap (i : ι) : IsMap (fun _ => True) (-ξ) (-κ) (vmap b ξ κ i) where
  hd _ := lin0 _
  ha _ _ _ := lin0 _
  hW {μ k x} h := by
    rcases mem_pt.1 h with h | ⟨rfl, rfl⟩
    · subst h; exact (lin0 (vmap b ξ κ i)).symm ▸ Submodule.zero_mem _
    · exact one_mem.2 (Or.inr ⟨by simp, by simp⟩)

/-- Every element is a finite sum of its components. -/
theorem coord_sum : ∀ (L : List (Let V)) (z : (bld (one H ξ κ) L).M), ∃ s : Finset ι,
    (∀ i ∉ s, lift (cmap b ξ κ i) L z = 0) ∧
      z = ∑ i ∈ s, lift (vmap b ξ κ i) L (lift (cmap b ξ κ i) L z)
  | [], z => by
    refine ⟨(b.repr z).support, fun i hi => Finsupp.notMem_support_iff.1 hi, ?_⟩
    exact (b.linearCombination_repr z).symm
  | l :: L, z => by
    classical
    have key : ∀ m n : (bld (one H ξ κ) L).M, ∃ s : Finset ι,
        (∀ i ∉ s, lift (cmap b ξ κ i) L m = 0 ∧ lift (cmap b ξ κ i) L n = 0) ∧
          m = ∑ i ∈ s, lift (vmap b ξ κ i) L (lift (cmap b ξ κ i) L m) ∧
          n = ∑ i ∈ s, lift (vmap b ξ κ i) L (lift (cmap b ξ κ i) L n) := by
      intro m n
      obtain ⟨s, h1, h2⟩ := coord_sum L m
      obtain ⟨t, h3, h4⟩ := coord_sum L n
      refine ⟨s ∪ t, fun i hi => ?_, ?_, ?_⟩
      · rw [Finset.mem_union, not_or] at hi; exact ⟨h1 i hi.1, h3 i hi.2⟩
      · refine h2.trans (Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_)
        rw [h1 i hi, map_zero]
      · refine h4.trans (Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_)
        rw [h3 i hi, map_zero]
    cases l with
    | v p =>
      obtain ⟨m, n⟩ := z
      obtain ⟨s, h1, h2, h3⟩ := key m n
      refine ⟨s, fun i hi => Prod.ext (h1 i hi).1 (h1 i hi).2, Prod.ext (h2.trans ?_) (h3.trans ?_)⟩
      · exact (Prod.fst_sum (s := s) (f := fun i => (lift (vmap b ξ κ i) L (lift (cmap b ξ κ i) L m),
          lift (vmap b ξ κ i) L (lift (cmap b ξ κ i) L n)))).symm
      · exact (Prod.snd_sum (s := s) (f := fun i => (lift (vmap b ξ κ i) L (lift (cmap b ξ κ i) L m),
          lift (vmap b ξ κ i) L (lift (cmap b ξ κ i) L n)))).symm
    | e p q =>
      obtain ⟨m, n⟩ := z
      obtain ⟨s, h1, h2, h3⟩ := key m n
      refine ⟨s, fun i hi => Prod.ext (h1 i hi).1 (h1 i hi).2, Prod.ext (h2.trans ?_) (h3.trans ?_)⟩
      · exact (Prod.fst_sum (s := s) (f := fun i => (lift (vmap b ξ κ i) L (lift (cmap b ξ κ i) L m),
          lift (vmap b ξ κ i) L (lift (cmap b ξ κ i) L n)))).symm
      · exact (Prod.snd_sum (s := s) (f := fun i => (lift (vmap b ξ κ i) L (lift (cmap b ξ κ i) L m),
          lift (vmap b ξ κ i) L (lift (cmap b ξ κ i) L n)))).symm

/-- Copies of an exact complex are exact. -/
theorem one_exact {L : List (Let V)} {μ : V → ℤ} {k : ℤ} (h : (bld (pt : Cx K V) L).Exact (μ - ξ) (k - κ)) :
    (bld (one (K := K) H ξ κ) L).Exact μ k := by
  intro z hz dz
  let b := Module.Basis.ofVectorSpace K H
  obtain ⟨s, -, h2⟩ := coord_sum (ξ := ξ) (κ := κ) b L z
  have hc := fun i => (coord_isMap (V := V) (ξ := ξ) (κ := κ) b i).lift L (fun l _ => by cases l <;> simp [Let.In])
  have hv := fun i => (vec_isMap (V := V) (ξ := ξ) (κ := κ) b i).lift L (fun l _ => by cases l <;> simp [Let.In])
  have key : ∀ i, ∃ y ∈ (bld (pt : Cx K V) L).W (μ - ξ) (k - κ + 1), (bld (pt : Cx K V) L).d y = lift (cmap b ξ κ i) L z :=
    fun i => h _ ((hc i).hW hz) (by rw [← (hc i).hd, dz, map_zero])
  choose y hy hy' using key
  refine ⟨∑ i ∈ s, lift (vmap b ξ κ i) L (y i), Submodule.sum_mem _ fun i _ =>
    mem_congr ((hv i).hW (hy i)) (by abel) (by ring), ?_⟩
  rw [map_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h2.symm
  rw [← (hv i).hd, hy' i]

end coordinates

/-- The inclusion of a subspace. -/
def inc (H : Submodule K X.M) (ξ : V → ℤ) (κ : ℤ) : (one (K := K) H ξ κ).M →ₗ[K] X.M := H.subtype

/-- **Künneth.** The letters `L` belong to vertices in `B`, where `X` has no letters. -/
theorem bld_conc {B : V → Prop} (hX : ∀ v, B v → X.Free v) {L : List (Let V)} (hL : ∀ l ∈ L, l.In B) (h1 : X.Gran)
    (h2 : (bld (pt : Cx K V) L).Gran) : (bld X L).Gran := by
  classical
  intro μ
  set ξ : V → ℤ := fun v => if B v then 0 else μ v with hξ
  obtain ⟨κ', h1⟩ := h1 ξ
  obtain ⟨κ, h2⟩ := h2 (μ - ξ)
  refine ⟨κ + κ', fun k hk => ?_⟩
  -- representatives of the homology
  set Z : Submodule K X.M := LinearMap.ker X.d ⊓ X.W ξ κ' with hZ
  set D : Submodule K X.M := (X.W ξ (κ' + 1)).map X.d with hD
  have hDZ : D ≤ Z := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨X.dd y, mem_congr (X.dW hy) rfl (by ring)⟩
  obtain ⟨H', hH'⟩ := Submodule.exists_isCompl (D.comap Z.subtype)
  set H : Submodule K X.M := H'.map Z.subtype with hH
  have hHZ : H ≤ Z := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hHD : ∀ x ∈ H, x ∈ D → x = 0 := by
    rintro _ ⟨y, hy, rfl⟩ hx
    have : y ∈ D.comap Z.subtype ⊓ H' := ⟨hx, hy⟩
    rw [hH'.inf_eq_bot, Submodule.mem_bot] at this
    rw [this, map_zero]
  have hsum : ∀ z ∈ Z, ∃ x ∈ H, ∃ y ∈ X.W ξ (κ' + 1), z = x + X.d y := by
    intro z hz
    have : (⟨z, hz⟩ : Z) ∈ D.comap Z.subtype ⊔ H' := by rw [hH'.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ⟨y, hy, e⟩, c, hc, e'⟩ := Submodule.mem_sup.1 this
    refine ⟨c.1, ⟨c, hc, rfl⟩, y, hy, ?_⟩
    rw [e, add_comm]; exact (congrArg Subtype.val e').symm
  have hf : IsMap B 0 0 (inc H ξ κ') := by
    refine ⟨fun x => ?_, fun v hv x => ?_, fun {ν k x} hx => ?_⟩
    · exact (lin0 (inc H ξ κ')).trans (hHZ x.2).1.symm
    · exact (lin0 (inc H ξ κ')).trans ((hX v hv).ann0 _).symm
    · rcases one_mem.1 hx with h | ⟨rfl, rfl⟩
      · subst h; exact (lin0 (inc H ξ κ')).symm ▸ Submodule.zero_mem _
      · exact mem_congr (hHZ x.2).2 (by simp) (by simp)
  have hcone : ∀ ν : V → ℤ, (∀ v, ¬ B v → ν v = ξ v) → ConeEx (inc H ξ κ') ν := by
    intro ν hν j x hx y hy _ dy
    by_cases hνξ : ν = ξ
    swap
    · have : ∃ v, B v ∧ ν v ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hνξ (funext fun v => by by_cases hv : B v; · rw [hc v hv, hξ]; simp [hv]
                                      · exact hν v hv)
      obtain ⟨v, hv, hv0⟩ := this
      have hy0 : y = 0 := (hX v hv).W0 hy hv0
      have hx0 : x = 0 := (one_mem.1 hx).resolve_right fun h => hνξ h.1
      subst hy0 hx0
      exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, rfl, by rw [lin0, map_zero, add_zero]⟩
    subst hνξ
    have hx0 : x = 0 := by
      rcases one_mem.1 hx with h | ⟨-, h⟩
      · exact h
      · refine Subtype.ext (hHD x.1 x.2 ⟨y, mem_congr hy rfl (by omega), dy⟩)
    subst hx0
    have dy : X.d y = 0 := dy.trans (lin0 (inc H ξ κ'))
    by_cases hj : j = κ'
    · subst hj
      obtain ⟨c, hc, w, hw, e⟩ := hsum y ⟨dy, hy⟩
      exact ⟨⟨c, hc⟩, one_mem.2 (Or.inr ⟨rfl, rfl⟩), w, hw, rfl, e⟩
    · obtain ⟨w, hw, e⟩ := h1 j hj y hy dy
      exact ⟨0, Submodule.zero_mem _, w, hw, rfl, by rw [lin0, zero_add, e]⟩
  intro z hz dz
  obtain ⟨x, hx, y, hy, dx, e⟩ := ConeEx.lift hf hcone L hL μ (fun v hv => by rw [hξ]; simp [hv]) k 0 (Submodule.zero_mem _) z hz
    (map_zero _) (by rw [dz, map_zero])
  obtain ⟨w, hw, e'⟩ := one_exact (H := H) (ξ := ξ) (κ := κ') (h2 (k - κ') (by omega)) x hx dx
  refine ⟨lift (inc H ξ κ') L w + y, Submodule.add_mem _ ?_ hy, ?_⟩
  · exact mem_congr ((hf.lift L hL).hW hw) (by simp) (by simp)
  · rw [map_add, ← (hf.lift L hL).hd, e', ← e]

theorem edgesIn_mem {G : SimpleGraph V} {A : Finset V} {e : V × V} (he : e ∈ edgesIn G A) : e.1 ∈ A ∧ e.2 ∈ A :=
  ⟨by_contra fun h => (edgesIn_ne h e he).1 rfl, by_contra fun h => (edgesIn_ne h e he).2 rfl⟩

/-- A union of two granular sets without edges between them. -/
theorem gran_union {G : SimpleGraph V} {A B : Finset V} (hd : ∀ x ∈ A, x ∉ B) (h : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (hA : (gcx K G A).Gran) (hB : (gcx K G B).Gran) : (gcx K G (A ∪ B)).Gran := by
  have e : Eqv (gcx K G (A ∪ B)) (gr (gcx K G A) B.toList (edgesIn G B)) := by
    refine (gcx_eqv (vs := B.toList ++ A.toList) (es := edgesIn G B ++ edgesIn G A) ?_ ?_ ?_ ?_).trans (gr_nest ?_ _).symm
    · refine List.Nodup.append (Finset.nodup_toList _) (Finset.nodup_toList _) fun x hx hy => ?_
      exact hd x (Finset.mem_toList.1 hy) (Finset.mem_toList.1 hx)
    · intro x; simp [or_comm]
    · rw [List.map_append]
      refine List.Nodup.append (nodup_edgesIn _ _) (nodup_edgesIn _ _) fun e hx hy => ?_
      have h1 := ((mem_edgesIn _ _).1 hx).2; have h2 := ((mem_edgesIn _ _).1 hy).2
      induction e with | _ a b => exact hd a (h2 a (by simp)) (h1 a (by simp))
    · intro e
      rw [List.map_append, List.mem_append, mem_edgesIn, mem_edgesIn]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, fun x hx => Finset.mem_union_right _ (h2 x hx)⟩
        · exact ⟨h1, fun x hx => Finset.mem_union_left _ (h2 x hx)⟩
      · rintro ⟨h1, h2⟩
        induction e with
        | _ a b =>
          have ab : G.Adj a b := h1
          have ha := h2 a (by simp); have hb := h2 b (by simp)
          rw [Finset.mem_union] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact Or.inr ⟨h1, by simp [ha, hb]⟩
          · exact (h a ha b hb ab).elim
          · exact (h b hb a ha ab.symm).elim
          · exact Or.inl ⟨h1, by simp [ha, hb]⟩
    · intro e he
      have := edgesIn_mem he
      rw [Finset.mem_toList, Finset.mem_toList]
      exact ⟨hd _ this.1, hd _ this.2⟩
  rw [e.gran_iff, gr_eq_bld]
  refine bld_conc (B := fun v => v ∈ B) (fun v hv => gcx_free fun hA => hd v hA hv) ?_ hA (by rw [← gr_eq_bld]; exact hB)
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
    exact edgesIn_mem he
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    exact Finset.mem_toList.1 hp

end Cx

/-- **Disjoint unions.** A graph is granular if and only if all its connected components are. -/
theorem gr_iff_components [Fintype V] {G : SimpleGraph V} [∀ c : G.ConnectedComponent, Fintype c] :
    Gr K G ↔ ∀ c : G.ConnectedComponent, Gr K c.toSimpleGraph := by
  classical
  refine ⟨fun H c => H.of_embedding (SimpleGraph.Embedding.induce _), fun H => ?_⟩
  have key : ∀ S : Finset G.ConnectedComponent, (Cx.gcx K G (Finset.univ.filter fun x => G.connectedComponentMk x ∈ S)).Gran := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : (Finset.univ.filter fun x => G.connectedComponentMk x ∈ (∅ : Finset G.ConnectedComponent)) = ∅ := by simp
      rw [this, Cx.gcx_empty.gran_iff]; exact Cx.gran_pt
    | insert c S hc ih =>
      have h2 := (gran_image (SimpleGraph.Embedding.induce (G := G) c.supp)).2 (H c)
      have e : (Finset.univ.filter fun x => G.connectedComponentMk x ∈ insert c S) =
          (Finset.univ.filter fun x => G.connectedComponentMk x ∈ S) ∪
            Finset.univ.map (SimpleGraph.Embedding.induce (G := G) c.supp).toEmbedding := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union, Finset.mem_map]
        rw [or_comm]
        exact or_congr_right ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
      have hm : ∀ y ∈ Finset.univ.map (SimpleGraph.Embedding.induce (G := G) c.supp).toEmbedding,
          G.connectedComponentMk y = c := by
        intro y hy
        obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hy
        exact z.2
      rw [e]
      refine Cx.gran_union (fun x hx hy => ?_) (fun x hx y hy h => ?_) ih h2
      · rw [Finset.mem_filter, hm x hy] at hx; exact hc hx.2
      · rw [Finset.mem_filter, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h, hm y hy] at hx
        exact hc hx.2
  have := key (Finset.univ.image G.connectedComponentMk)
  rwa [Finset.filter_true_of_mem fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)] at this

end Granular
