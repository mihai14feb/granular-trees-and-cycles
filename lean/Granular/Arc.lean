import Granular.Transport
import Granular.Necessity

/-!
# The length of an arc does not matter

Four consecutive vertices of degree two can be replaced by three, and conversely, without changing whether the graph is
granular. Everything is done for lists: `gr pt (ps ++ vs) (es ++ fs)` is the complex of a graph with the vertices `ps ++ vs`
and the edges `es ++ fs`, where the edges `fs` lie in `vs`.
-/

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]
namespace Cx

section local_rules
variable {R : Cx K V} {a b p q r x : V}

theorem Nonneg.inner1 (h : R.Nonneg) (a p b : V) : (inner1 R a p b).Nonneg :=
  Nonneg.addEdge (Nonneg.addEdge (h.addVertex p) p b) a p

/-- Deleting an inner vertex. -/
theorem gran_of_inner1 (hR : R.Nonneg) (hp : R.Free p) (H : (inner1 R a p b).Gran) : R.Gran := by
  intro μ
  by_cases h : μ p = 0
  · obtain ⟨κ, hκ⟩ := H μ
    refine ⟨κ, fun k hk => ?_⟩
    have := hκ k hk
    rwa [exact_edge_zero (Nonneg.addEdge (hR.addVertex p) p b) (Or.inr h), exact_edge_zero (hR.addVertex p) (Or.inl h),
      exact_vertex_zero hR h] at this
  · exact hp.conc h

/-- Deleting a leaf. -/
theorem gran_of_hang (hR : R.Nonneg) (hp : R.Free p) (H : (R.hang p a).Gran) : R.Gran := by
  intro μ
  by_cases h : μ p = 0
  · obtain ⟨κ, hκ⟩ := H μ
    refine ⟨κ, fun k hk => ?_⟩
    have := hκ k hk
    rwa [exact_edge_zero (hR.addVertex p) (Or.inl h), exact_vertex_zero hR h] at this
  · exact hp.conc h

/-- One more vertex at the end of a leg. -/
theorem gran_longer (hq : R.Free q) (hx : R.Free x) (hxq : x ≠ q) (hrq : r ≠ q) (hrx : r ≠ x) (H0 : R.Gran)
    (H : (R.hang q r).Gran) : ((R.hang q r).hang x q).Gran :=
  gran_leaf (hx.hang hxq (Ne.symm hrx)) (Ne.symm hxq) H (gran_leg hq hrq H0)

/-- **Contraction.** One of two adjacent inner vertices can be removed. -/
theorem inner1_of_inner2 (hp : R.Free p) (hq : R.Free q) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p)
    (hbq : b ≠ q) (H0 : R.Gran) (H : (inner2 R a p q b).Gran) : (inner1 R a p b).Gran := by
  intro μ
  by_cases h : μ q = 0
  · by_cases h1 : μ p = 1
    · obtain ⟨κ, hκ⟩ := H (μ + Pi.single p 1 + Pi.single q 1 + Pi.single q 1)
      refine ⟨κ - 2, fun k hk => ?_⟩
      have := rule22_symm hp hq hpq hap haq hbp hbq (by simp [h1, hpq]) (by simp [h, hpq.symm])
        (hκ (k + 2) (by omega))
      rw [add_sub_cancel_right] at this
      exact Exact.congr this (by abel)
    · by_cases h2 : μ p = 2
      · obtain ⟨κ, hκ⟩ := H (μ - Pi.single p 1 + Pi.single q 1)
        refine ⟨κ, fun k hk => ?_⟩
        exact Exact.congr (rule11_symm hp hq hpq hap haq hbp hbq (by simp [h2, hpq]) (by simp [h, hpq.symm]) (hκ k hk))
          (by abel)
      · exact inner1_conc hp hap hbp H0 h1 h2
  · exact (((hq.addVertex hpq.symm).addEdge hpq.symm hbq.symm).addEdge haq.symm hpq.symm).conc h

/-- Two adjacent inner vertices with the same weight `1` or `2` can be replaced by one. -/
theorem inner2_conc_eq (hp : R.Free p) (hq : R.Free q) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p)
    (hbq : b ≠ q) (H : (inner1 R a p b).Gran) {μ : V → ℤ} (h : μ p = 1 ∧ μ q = 1 ∨ μ p = 2 ∧ μ q = 2) :
    (inner2 R a p q b).Conc μ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨κ, hκ⟩ := H (μ + Pi.single p 1 - Pi.single q 1)
    exact ⟨κ, fun k hk => rule11 hp hq hpq hap haq hbp hbq h1 h2 (hκ k hk)⟩
  · obtain ⟨κ, hκ⟩ := H (μ - Pi.single p 1 - Pi.single q 1 - Pi.single q 1)
    exact ⟨κ + 2, fun k hk => rule22 hp hq hpq hap haq hbp hbq h1 h2 (hκ (k - 2) (by omega))⟩

/-- Two adjacent inner vertices with the weights `1` and `2` can be replaced by an edge. -/
theorem inner2_conc_ne (hp : R.Free p) (hq : R.Free q) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p)
    (hbq : b ≠ q) {μ : V → ℤ} (h : μ p = 1 ∧ μ q = 2 ∨ μ p = 2 ∧ μ q = 1)
    (H : ∀ ν : V → ℤ, (∀ x, x ≠ p → x ≠ q → ν x = μ x) → (R.addEdge a b).Conc ν) : (inner2 R a p q b).Conc μ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨κ, hκ⟩ := H (μ - Pi.single p 1 - Pi.single q 1 - Pi.single q 1) (fun x hx hx' => by simp [hx, hx'])
    exact ⟨κ + 2, fun k hk => rule12 hp hq hpq hap haq hbp hbq h1 h2 (hκ (k - 2) (by omega))⟩
  · obtain ⟨κ, hκ⟩ := H (μ - Pi.single p 1 - Pi.single p 1 - Pi.single q 1) (fun x hx hx' => by simp [hx, hx'])
    exact ⟨κ + 2, fun k hk => rule21 hp hq hpq hap haq hbp hbq h1 h2 (hκ (k - 2) (by omega))⟩

end local_rules

/-! ### Four inner vertices and three inner vertices -/

section four
variable {R : Cx K V} {a b p₁ p₂ p₃ p₄ : V}

theorem perm_coe {A : Type*} {l l' : List A} (h : (l : Multiset A) = l') : l.Perm l' := Multiset.coe_eq_coe.1 h

/-- The two sides differ by the order of the vertices and by the order and the orientation of the edges. -/
theorem gr_reorder {ps ps' : List V} {es es' : List (V × V)} (hn : ps.Nodup) (h : (ps : Multiset V) = ps')
    (h' : ((es.map fun e => s(e.1, e.2) : List (Sym2 V)) : Multiset (Sym2 V)) = (es'.map fun e => s(e.1, e.2) : List (Sym2 V))) :
    Eqv (gr R ps es) (gr R ps' es') :=
  (gr_perm_vertices (perm_coe h) hn _).trans (gr_same_edges (perm_coe h'))

local macro "shuffle" : tactic => `(tactic| (
  simp only [List.map_cons, List.map_nil, ← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add]
  try simp only [Sym2.eq_swap (a := a) (b := p₁), Sym2.eq_swap (a := p₁) (b := p₂), Sym2.eq_swap (a := p₂) (b := p₃)]
  try abel))

/-- **Three inner vertices are enough.** If the graphs with three inner vertices are granular, so is the graph with four. -/
theorem gran_four (hR : R.Nonneg) (h₁ : R.Free p₁) (h₂ : R.Free p₂) (h₃ : R.Free p₃) (h₄ : R.Free p₄)
    (hn : [a, b, p₁, p₂, p₃, p₄].Nodup ∨ a = b ∧ [b, p₁, p₂, p₃, p₄].Nodup)
    (H123 : (gr R [p₁, p₂, p₃] (pathE a [p₁, p₂, p₃] b)).Gran) (H124 : (gr R [p₁, p₂, p₄] (pathE a [p₁, p₂, p₄] b)).Gran)
    (H134 : (gr R [p₁, p₃, p₄] (pathE a [p₁, p₃, p₄] b)).Gran) :
    (gr R [p₁, p₂, p₃, p₄] (pathE a [p₁, p₂, p₃, p₄] b)).Gran := by
  have hd : (a ≠ p₁ ∧ a ≠ p₂ ∧ a ≠ p₃ ∧ a ≠ p₄) ∧ (b ≠ p₁ ∧ b ≠ p₂ ∧ b ≠ p₃ ∧ b ≠ p₄) ∧ (p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄) ∧
      (p₂ ≠ p₃ ∧ p₂ ≠ p₄) ∧ p₃ ≠ p₄ := by
    rcases hn with hn | ⟨rfl, hn⟩ <;> simp at hn <;> tauto
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hd
  have i1 := a1.symm; have i2 := a2.symm; have i3 := a3.symm; have i4 := a4.symm
  have j1 := b1.symm; have j2 := b2.symm; have j3 := b3.symm; have j4 := b4.symm
  have k12 := h12.symm; have k13 := h13.symm; have k14 := h14.symm; have k23 := h23.symm; have k24 := h24.symm
  have k34 := h34.symm
  have nn : ∀ ps es, (gr R ps es).Nonneg := fun ps es => nonneg_gr hR ps es
  have h0 := path_like_edge 3 R [p₁, p₂, p₃] a (b := b) rfl (by norm_num) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
  have hE : (gr R [p₁, p₂, p₃] (pathE a [p₁, p₂, p₃] b)).Gran := H123
  simp only [pathE] at H123 H124 H134 ⊢
  -- the graphs with three inner vertices, seen from one of them
  have e3 : Eqv (gr R [p₁, p₂, p₃] [(a, p₁), (p₁, p₂), (p₂, p₃), (p₃, b)])
      (inner1 (gr R [p₁, p₂] [(a, p₁), (p₁, p₂)]) p₂ p₃ b) :=
    (gr_reorder (ps' := [p₃, p₁, p₂]) (es' := [(p₂, p₃), (p₃, b), (a, p₁), (p₁, p₂)]) (by simp [*]) (by shuffle)
      (by shuffle)).trans (eqv_inner1 (by simp [*]))
  have e2 : Eqv (gr R [p₁, p₂, p₄] [(a, p₁), (p₁, p₂), (p₂, p₄), (p₄, b)])
      (inner1 (gr R [p₁, p₄] [(a, p₁), (p₄, b)]) p₁ p₂ p₄) :=
    (gr_reorder (ps' := [p₂, p₁, p₄]) (es' := [(p₁, p₂), (p₂, p₄), (a, p₁), (p₄, b)]) (by simp [*]) (by shuffle)
      (by shuffle)).trans (eqv_inner1 (by simp [*]))
  have e1 : Eqv (gr R [p₁, p₃, p₄] [(a, p₁), (p₁, p₃), (p₃, p₄), (p₄, b)])
      (inner1 (gr R [p₃, p₄] [(p₃, p₄), (p₄, b)]) a p₁ p₃) := eqv_inner1 (by simp [*])
  have I3 := (e3.gran_iff).1 H123
  have I2 := (e2.gran_iff).1 H124
  have I1 := (e1.gran_iff).1 H134
  -- the graphs without one or two inner vertices
  have B12 := gran_of_inner1 (nn _ _) (gr_free h₃ (by simp [*]) (by simp [*])) I3
  have B14 := gran_of_inner1 (nn _ _) (gr_free h₂ (by simp [*]) (by simp [*])) I2
  have B34 := gran_of_inner1 (nn _ _) (gr_free h₁ (by simp [*]) (by simp [*])) I1
  have f34 : Eqv (gr R [p₃, p₄] [(p₃, p₄), (p₄, b)]) ((gr R [p₄] [(p₄, b)]).hang p₃ p₄) := gr_hang (by simp [*])
  have f12 : Eqv (gr R [p₁, p₂] [(a, p₁), (p₁, p₂)]) ((gr R [p₁] [(a, p₁)]).hang p₂ p₁) :=
    (gr_reorder (ps' := [p₂, p₁]) (es' := [(p₂, p₁), (a, p₁)]) (by simp [*]) (by shuffle) (by shuffle)).trans
      (gr_hang (by simp [*]))
  have f14 : Eqv (gr R [p₁, p₄] [(a, p₁), (p₄, b)]) ((gr R [p₁] [(a, p₁)]).hang p₄ b) :=
    (gr_reorder (ps' := [p₄, p₁]) (es' := [(p₄, b), (a, p₁)]) (by simp [*]) (by shuffle) (by shuffle)).trans
      (gr_hang (by simp [*]))
  have f41 : Eqv (gr R [p₁, p₄] [(a, p₁), (p₄, b)]) ((gr R [p₄] [(p₄, b)]).hang p₁ a) :=
    (gr_reorder (ps' := [p₁, p₄]) (es' := [(p₁, a), (p₄, b)]) (by simp [*]) (by shuffle) (by shuffle)).trans
      (gr_hang (by simp [*]))
  have B4 := gran_of_hang (nn _ _) (gr_free h₃ (by simp [*]) (by simp [*])) ((f34.gran_iff).1 B34)
  have B1 := gran_of_hang (nn _ _) (gr_free h₂ (by simp [*]) (by simp [*])) ((f12.gran_iff).1 B12)
  have D1 : (gr R [p₂, p₃, p₄] [(p₂, p₃), (p₃, p₄), (p₄, b)]).Gran := by
    rw [((gr_hang (by simp [*])).trans (f34.hang p₂ p₃)).gran_iff]
    exact gran_longer (gr_free h₃ (by simp [*]) (by simp [*])) (gr_free h₂ (by simp [*]) (by simp [*])) h23 k34 k24 B4
      ((f34.gran_iff).1 B34)
  have D4 : (gr R [p₁, p₂, p₃] [(a, p₁), (p₁, p₂), (p₂, p₃)]).Gran := by
    rw [((gr_reorder (ps' := [p₃, p₁, p₂]) (es' := [(p₃, p₂), (a, p₁), (p₁, p₂)]) (by simp [*]) (by shuffle)
      (by shuffle)).trans ((gr_hang (by simp [*])).trans (f12.hang p₃ p₂))).gran_iff]
    exact gran_longer (gr_free h₂ (by simp [*]) (by simp [*])) (gr_free h₃ (by simp [*]) (by simp [*])) k23 h12 h13 B1
      ((f12.gran_iff).1 B12)
  have D2 : (gr R [p₁, p₃, p₄] [(a, p₁), (p₃, p₄), (p₄, b)]).Gran := by
    rw [((gr_reorder (ps' := [p₃, p₁, p₄]) (es' := [(p₃, p₄), (a, p₁), (p₄, b)]) (by simp [*]) (by shuffle)
      (by shuffle)).trans ((gr_hang (by simp [*])).trans (f14.hang p₃ p₄))).gran_iff]
    exact gran_longer (gr_free h₄ (by simp [*]) (by simp [*])) (gr_free h₃ (by simp [*]) (by simp [*])) h34 b4 b3 B1
      ((f14.gran_iff).1 B14)
  have D3 : (gr R [p₁, p₂, p₄] [(a, p₁), (p₁, p₂), (p₄, b)]).Gran := by
    rw [((gr_reorder (ps' := [p₂, p₁, p₄]) (es' := [(p₂, p₁), (a, p₁), (p₄, b)]) (by simp [*]) (by shuffle)
      (by shuffle)).trans ((gr_hang (by simp [*])).trans (f41.hang p₂ p₁))).gran_iff]
    exact gran_longer (gr_free h₁ (by simp [*]) (by simp [*])) (gr_free h₂ (by simp [*]) (by simp [*])) k12 a1 a2 B4
      ((f41.gran_iff).1 B14)
  intro μ
  by_cases m1 : μ p₁ = 1 ∨ μ p₁ = 2
  swap
  · rw [(eqv_inner1 (by simp [*]) : Eqv _ (inner1 (gr R [p₂, p₃, p₄] [(p₂, p₃), (p₃, p₄), (p₄, b)]) a p₁ p₂)).conc_iff]
    exact inner1_conc (gr_free h₁ (by simp [*]) (by simp [*])) a1 k12 D1 (by tauto) (by tauto)
  by_cases m2 : μ p₂ = 1 ∨ μ p₂ = 2
  swap
  · rw [((gr_reorder (ps' := [p₂, p₁, p₃, p₄]) (es' := [(p₁, p₂), (p₂, p₃), (a, p₁), (p₃, p₄), (p₄, b)]) (by simp [*])
      (by shuffle) (by shuffle)).trans (eqv_inner1 (by simp [*]))).conc_iff]
    exact inner1_conc (gr_free h₂ (by simp [*]) (by simp [*])) h12 k23 D2 (by tauto) (by tauto)
  by_cases m3 : μ p₃ = 1 ∨ μ p₃ = 2
  swap
  · rw [((gr_reorder (ps' := [p₃, p₁, p₂, p₄]) (es' := [(p₂, p₃), (p₃, p₄), (a, p₁), (p₁, p₂), (p₄, b)]) (by simp [*])
      (by shuffle) (by shuffle)).trans (eqv_inner1 (by simp [*]))).conc_iff]
    exact inner1_conc (gr_free h₃ (by simp [*]) (by simp [*])) h23 k34 D3 (by tauto) (by tauto)
  by_cases m4 : μ p₄ = 1 ∨ μ p₄ = 2
  swap
  · rw [((gr_reorder (ps' := [p₄, p₁, p₂, p₃]) (es' := [(p₃, p₄), (p₄, b), (a, p₁), (p₁, p₂), (p₂, p₃)]) (by simp [*])
      (by shuffle) (by shuffle)).trans (eqv_inner1 (by simp [*]))).conc_iff]
    exact inner1_conc (gr_free h₄ (by simp [*]) (by simp [*])) h34 b4 D4 (by tauto) (by tauto)
  by_cases c34 : μ p₃ = μ p₄
  · rw [((gr_reorder (ps' := [p₃, p₄, p₁, p₂]) (es' := [(p₂, p₃), (p₃, p₄), (p₄, b), (a, p₁), (p₁, p₂)]) (by simp [*])
      (by shuffle) (by shuffle)).trans (eqv_inner2 (by simp [*]) (by simp [*]))).conc_iff]
    exact inner2_conc_eq (gr_free h₃ (by simp [*]) (by simp [*])) (gr_free h₄ (by simp [*]) (by simp [*])) h34 h23 h24 b3 b4
      I3 (by omega)
  by_cases c23 : μ p₂ = μ p₃
  · rw [((gr_reorder (ps' := [p₂, p₃, p₁, p₄]) (es' := [(p₁, p₂), (p₂, p₃), (p₃, p₄), (a, p₁), (p₄, b)]) (by simp [*])
      (by shuffle) (by shuffle)).trans (eqv_inner2 (by simp [*]) (by simp [*]))).conc_iff]
    exact inner2_conc_eq (gr_free h₂ (by simp [*]) (by simp [*])) (gr_free h₃ (by simp [*]) (by simp [*])) h23 h12 h13 k24 k34
      I2 (by omega)
  rw [(eqv_inner2 (by simp [*]) (by simp [*]) :
    Eqv _ (inner2 (gr R [p₃, p₄] [(p₃, p₄), (p₄, b)]) a p₁ p₂ p₃)).conc_iff]
  by_cases c12 : μ p₁ = μ p₂
  · exact inner2_conc_eq (gr_free h₁ (by simp [*]) (by simp [*])) (gr_free h₂ (by simp [*]) (by simp [*])) h12 a1 a2 k13 k23
      I1 (by omega)
  refine inner2_conc_ne (gr_free h₁ (by simp [*]) (by simp [*])) (gr_free h₂ (by simp [*]) (by simp [*])) h12 a1 a2 k13 k23
    (by omega) fun ν hν => ?_
  have v3 := hν p₃ k13 k23
  have v4 := hν p₄ k14 k24
  refine Conc.congr (μ := ν) ?_ rfl
  change (gr R [p₃, p₄] ((a, p₃) :: (p₃, p₄) :: (p₄, b) :: [])).Conc ν
  rw [(eqv_inner2 (by simp) (by simp) : Eqv (gr R [p₃, p₄] [(a, p₃), (p₃, p₄), (p₄, b)])
    (inner2 (gr R [] []) a p₃ p₄ b)).conc_iff]
  refine inner2_conc_ne h₃ h₄ h34 a3 a4 b3 b4 (by omega) fun ξ _ => ?_
  by_cases z : ∀ p ∈ [p₁, p₂, p₃], ξ p = 0
  · obtain ⟨ζ, -, h⟩ := h0 ξ z
    exact h (hE ζ)
  · push Not at z
    obtain ⟨p, hp, hz⟩ := z
    have : R.Free p ∧ p ≠ a ∧ p ≠ b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩
    exact (this.1.addEdge this.2.1 this.2.2).conc hz

/-- Four inner vertices can be replaced by three. -/
theorem gran_three (h₃ : R.Free p₃) (h₄ : R.Free p₄)
    (hd : (a ≠ p₁ ∧ a ≠ p₂ ∧ a ≠ p₃ ∧ a ≠ p₄) ∧ (b ≠ p₁ ∧ b ≠ p₂ ∧ b ≠ p₃ ∧ b ≠ p₄) ∧ (p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄) ∧
      (p₂ ≠ p₃ ∧ p₂ ≠ p₄) ∧ p₃ ≠ p₄)
    (H0 : (gr R [p₁, p₂] [(a, p₁), (p₁, p₂)]).Gran) (H : (gr R [p₁, p₂, p₃, p₄] (pathE a [p₁, p₂, p₃, p₄] b)).Gran) :
    (gr R [p₁, p₂, p₃] (pathE a [p₁, p₂, p₃] b)).Gran := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c2, c3, c4⟩, ⟨d3, d4⟩, e4⟩ := hd
  have n1 := a1.symm; have n2 := a2.symm; have n3 := a3.symm; have n4 := a4.symm; have m1 := b1.symm; have m2 := b2.symm
  have m3 := b3.symm; have m4 := b4.symm; have k2 := c2.symm; have k3 := c3.symm; have k4 := c4.symm; have l3 := d3.symm
  have l4 := d4.symm; have o4 := e4.symm
  have e : Eqv (gr R [p₁, p₂, p₃] [(a, p₁), (p₁, p₂), (p₂, p₃), (p₃, b)])
      (inner1 (gr R [p₁, p₂] [(a, p₁), (p₁, p₂)]) p₂ p₃ b) :=
    (gr_reorder (ps' := [p₃, p₁, p₂]) (es' := [(p₂, p₃), (p₃, b), (a, p₁), (p₁, p₂)]) (by simp [*]) (by shuffle)
      (by shuffle)).trans (eqv_inner1 (by simp [*]))
  have e' : Eqv (gr R [p₁, p₂, p₃, p₄] [(a, p₁), (p₁, p₂), (p₂, p₃), (p₃, p₄), (p₄, b)])
      (inner2 (gr R [p₁, p₂] [(a, p₁), (p₁, p₂)]) p₂ p₃ p₄ b) :=
    (gr_reorder (ps' := [p₃, p₄, p₁, p₂]) (es' := [(p₂, p₃), (p₃, p₄), (p₄, b), (a, p₁), (p₁, p₂)]) (by simp [*]) (by shuffle)
      (by shuffle)).trans (eqv_inner2 (by simp [*]) (by simp [*]))
  refine e.gran_iff.2 (inner1_of_inner2 (gr_free h₃ (by simp [*]) (by simp [*])) (gr_free h₄ (by simp [*]) (by simp [*])) e4 d3 d4
    b3 b4 H0 (e'.gran_iff.1 H))

end four

end Cx
end Granular
