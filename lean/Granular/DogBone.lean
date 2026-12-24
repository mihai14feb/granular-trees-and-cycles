import Granular.Forest
import Granular.Cycle

/-!
# Weight zero, and the dog bone

Vertices of weight zero can be deleted. A path between two vertices `u`, `v`, each with two further leaves, is not
granular unless the path has exactly two edges. All results of this file hold over every field.
-/

set_option linter.unusedSimpArgs false

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]
namespace Cx

/-! ### Weights are nonnegative -/

/-- Elements of negative weight vanish. -/
def Nonneg (C : Cx K V) : Prop := ∀ {v : V} {μ : V → ℤ} {k : ℤ} {m : C.M}, m ∈ C.W μ k → μ v < 0 → m = 0

theorem single_nonneg (p v : V) : (0 : ℤ) ≤ (Pi.single p 1 : V → ℤ) v := by
  by_cases h : v = p
  · subst h; simp
  · simp [h]

theorem nonneg_pt : (pt : Cx K V).Nonneg := fun {v} _ _ _ hm h =>
  pt_zero (fun e => by have := congrFun e.1 v; simp at this; omega) hm

theorem Nonneg.addVertex {C : Cx K V} (h : C.Nonneg) (p : V) : (C.addVertex p).Nonneg := by
  rintro v μ k ⟨m, n⟩ ⟨hm, hn⟩ hv
  refine Prod.ext (h hm hv) (h (v := v) hn ?_)
  have := single_nonneg p v
  simp only [Pi.sub_apply]; omega

theorem Nonneg.addEdge {C : Cx K V} (h : C.Nonneg) (a b : V) : (C.addEdge a b).Nonneg := by
  rintro v μ k ⟨m, n⟩ ⟨hm, hn⟩ hv
  refine Prod.ext (h hm hv) (h (v := v) hn ?_)
  have := single_nonneg a v
  have := single_nonneg b v
  simp only [Pi.sub_apply]; omega

theorem nonneg_gr {C : Cx K V} (h : C.Nonneg) (vs : List V) (es : List (V × V)) : (gr C vs es).Nonneg := by
  induction es with
  | nil =>
    induction vs with
    | nil => exact h
    | cons v vs ih => exact ih.addVertex v
  | cons e es ih => exact ih.addEdge _ _

/-! ### Deleting vertices of weight zero -/

section
variable {C : Cx K V} {a b p : V} {μ : V → ℤ} {k : ℤ}

theorem exact_edge_zero (hC : C.Nonneg) (h : μ a = 0 ∨ μ b = 0) : (C.addEdge a b).Exact μ k ↔ C.Exact μ k := by
  have z : ∀ {l : ℤ} {m : C.M}, m ∈ C.W (μ - Pi.single a 1 - Pi.single b 1) l → m = 0 := by
    intro l m hm
    have h1 := single_nonneg a b
    have h2 := single_nonneg b a
    rcases h with h | h
    · exact hC (v := a) hm (by simp only [Pi.sub_apply, Pi.single_eq_same]; omega)
    · exact hC (v := b) hm (by simp only [Pi.sub_apply, Pi.single_eq_same]; omega)
  have z' : ∀ {l : ℤ} {m : C.M}, m ∈ C.W μ l → C.ann a (C.ann b m) = 0 := fun hm =>
    z (mem_congr (C.aW _ (C.aW _ hm)) (by abel) rfl)
  constructor
  · intro H m hm dm
    obtain ⟨⟨y, y'⟩, ⟨hy, -⟩, e⟩ := H (m, 0) ⟨hm, Submodule.zero_mem _⟩ (by simp [dm, z' hm])
    exact ⟨y, hy, congrArg Prod.fst e⟩
  · rintro H ⟨m, n⟩ ⟨hm, hn⟩ dz
    obtain rfl := z hn
    obtain ⟨y, hy, e⟩ := H m hm (congrArg Prod.fst dz)
    exact ⟨(y, 0), ⟨hy, Submodule.zero_mem _⟩, by simp [e, z' hy]⟩

theorem exact_vertex_zero (hC : C.Nonneg) (h : μ p = 0) : (C.addVertex p).Exact μ k ↔ C.Exact μ k := by
  constructor
  · intro H m hm dm
    obtain ⟨⟨y, y'⟩, ⟨hy, -⟩, e⟩ := H (m, 0) ⟨hm, Submodule.zero_mem _⟩ (by simp [dm])
    exact ⟨y, hy, congrArg Prod.fst e⟩
  · rintro H ⟨m, n⟩ ⟨hm, hn⟩ dz
    obtain rfl : n = 0 := hC (v := p) hn (by simp [h])
    obtain ⟨y, hy, e⟩ := H m hm (congrArg Prod.fst dz)
    exact ⟨(y, 0), ⟨hy, Submodule.zero_mem _⟩, by simp [e]⟩

variable {G : SimpleGraph V} {A B : Finset V}

theorem gcx_zero (hp : p ∈ A) (h : μ p = 0) : (gcx K G A).Exact μ k ↔ (gcx K G (A.erase p)).Exact μ k := by
  set t : V × V → Bool := fun e => decide (e.1 = p ∨ e.2 = p) with ht
  set E := edgesIn G A with hE
  have strip : ∀ T : List (V × V), (∀ e ∈ T, e.1 = p ∨ e.2 = p) →
      ((gr (pt : Cx K V) A.toList (T ++ E.filter (fun e => !t e))).Exact μ k ↔
        (gr (pt : Cx K V) A.toList (E.filter fun e => !t e)).Exact μ k) := by
    intro T hT
    induction T with
    | nil => exact Iff.rfl
    | cons e T ih =>
      refine Iff.trans ?_ (ih fun e he => hT e (by simp [he]))
      exact exact_edge_zero (nonneg_gr nonneg_pt _ _) ((hT e (by simp)).imp (fun e' => by rw [e', h]) (fun e' => by rw [e', h]))
  have h1 : Eqv (gcx K G A) (gr pt A.toList (E.filter t ++ E.filter fun e => !t e)) :=
    gr_perm_edges (List.filter_append_perm t E).symm
  have hne : ∀ e ∈ E.filter (fun e => !t e), e.1 ≠ p ∧ e.2 ≠ p := by
    intro e he; simpa [ht] using (List.mem_filter.1 he).2
  have h2 : Eqv (gr (pt : Cx K V) A.toList (E.filter fun e => !t e))
      ((gr pt (A.erase p).toList (E.filter fun e => !t e)).addVertex p) := by
    refine (gr_perm_vertices ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).2 ?_) (Finset.nodup_toList _) _).trans
      (gr_move hne)
    · simp [Finset.nodup_toList]
    · intro x; by_cases hx : x = p <;> simp [hx, hp]
  have h3 : Eqv (gcx K G (A.erase p)) (gr pt (A.erase p).toList (E.filter fun e => !t e)) := by
    refine gcx_eqv (Finset.nodup_toList _) (by simp) ((nodup_edgesIn G A).sublist (List.filter_sublist.map _)) ?_
    intro e
    constructor
    · intro he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      obtain ⟨g1, g2⟩ := (mem_edgesIn G A).1 (List.mem_map_of_mem (List.mem_filter.1 hx).1)
      refine ⟨g1, fun y hy => Finset.mem_erase.2 ⟨?_, g2 y hy⟩⟩
      rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact (hne x hx).1
      · exact (hne x hx).2
    · rintro ⟨g1, g2⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((mem_edgesIn G A).2 ⟨g1, fun y hy => Finset.mem_of_mem_erase (g2 y hy)⟩)
      refine List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, ?_⟩, rfl⟩
      have n1 := (Finset.mem_erase.1 (g2 x.1 (by simp))).1
      have n2 := (Finset.mem_erase.1 (g2 x.2 (by simp))).1
      simp [ht, n1, n2]
  rw [h1.exact_iff, strip _ (fun e he => by simpa [ht] using (List.mem_filter.1 he).2), h2.exact_iff,
    exact_vertex_zero (nonneg_gr nonneg_pt _ _) h, h3.exact_iff]

/-- Only the vertices of nonzero weight matter. -/
theorem gcx_restrict (D : Finset V) (hD : ∀ x ∈ D, μ x = 0) (hB : ∀ x ∈ D, x ∉ B) :
    (gcx K G (B ∪ D)).Exact μ k ↔ (gcx K G B).Exact μ k := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert d D hd ih =>
    have e : (B ∪ insert d D).erase d = B ∪ D := by
      have := hB d (by simp)
      ext x; by_cases hx : x = d
      · subst hx; simp [this, hd]
      · simp [hx]
    rw [gcx_zero (p := d) (by simp) (hD d (by simp)), e]
    exact ih (fun x hx => hD x (by simp [hx])) (fun x hx => hB x (by simp [hx]))

end

/-! ### Leaves of weight one -/

section
variable {X : Cx K V} {l r : V} {μ : V → ℤ} {k : ℤ}

theorem leaf_symm (hl : r ≠ l) (H : (X.hang l r).Exact μ k) :
    (X.cone r).Exact (μ - Pi.single l 1) (k - 1) := by
  rintro ⟨m, n⟩ ⟨hm, hn⟩ dz
  simp at dz
  obtain ⟨d1, d2⟩ := dz
  obtain ⟨⟨⟨y0, y1⟩, w0, w1⟩, ⟨⟨-, hy1⟩, hw0, -⟩, e⟩ := H ((0, m), (n, 0))
    ⟨⟨Submodule.zero_mem _, hm⟩, hn, Submodule.zero_mem _⟩ (by
      simp [hl, d1]; linear_combination (norm := module) -d2)
  simp [hl] at e
  obtain ⟨⟨-, e1⟩, e2, -⟩ := e
  refine ⟨(-y1, -w0), ⟨Submodule.neg_mem _ (mem_congr hy1 rfl (by ring)), Submodule.neg_mem _ (mem_congr hw0 rfl (by ring))⟩, ?_⟩
  simp [e1]; linear_combination (norm := module) e2

theorem conc_leaf {ws : List V} (hw : l ∉ ws) (hl : r ≠ l)
    (H : ((X.hang l r).conesL ws).Conc μ) : (X.conesL (r :: ws)).Conc (μ - Pi.single l 1) := by
  rw [(conesL_hang X l r hw).conc_iff] at H
  obtain ⟨κ, h⟩ := H
  refine ⟨κ - 1, fun k hk => ?_⟩
  have := leaf_symm (k := k + 1) hl (h (k + 1) (by omega))
  rwa [add_sub_cancel_right] at this

end

/-! ### Two adjacent vertices with two leaves each -/

section
variable {C : Cx K V} {u v : V} {μ : V → ℤ}

theorem cones_not_exact_zero {one : C.M} (h1 : one ∈ C.W (μ - Pi.single v 1 - Pi.single u 1) 0) (d1 : C.d one = 0)
    (a1 : C.ann u one = 0) (a2 : C.ann v one = 0) (z1 : ∀ m ∈ C.W (μ - Pi.single v 1 - Pi.single u 1) 1, m = 0)
    (h0 : one ≠ 0) : ¬ ((((C.cone u).cone u).cone v).cone v).Exact μ 0 := by
  intro H
  obtain ⟨y, hy, e⟩ := H ((((0, 0), (0, 0)), ((0, one), (0, 0))), (((0, 0), (0, 0)), ((0, 0), (0, 0))))
    ⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, Submodule.zero_mem _, Submodule.zero_mem _⟩,
      ⟨Submodule.zero_mem _, h1⟩, Submodule.zero_mem _, Submodule.zero_mem _⟩,
      ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, Submodule.zero_mem _, Submodule.zero_mem _⟩,
      ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, Submodule.zero_mem _, Submodule.zero_mem _⟩
    (by simp [d1, a1, a2])
  obtain ⟨⟨⟨⟨a, b⟩, c, d⟩, ⟨e', f⟩, g, h⟩, ⟨⟨i, j⟩, k, l⟩, ⟨m, n⟩, p, q⟩ := y
  obtain ⟨⟨⟨-, -⟩, ⟨-, hf⟩, hg, -⟩, ⟨⟨-, hj⟩, hk, -⟩, -⟩ := hy
  obtain rfl := z1 f hf
  obtain rfl := z1 g hg
  obtain rfl := z1 j hj
  obtain rfl := z1 k hk
  clear hf hg hj hk
  simp at e
  obtain ⟨⟨-, ⟨-, e1⟩, e2, -⟩, ⟨⟨-, e3⟩, e4, -⟩, -⟩ := e
  exact h0 (by linear_combination (norm := module) e2 + e3 - e1 - e4)

theorem cones_not_exact_one {y : C.M} (h1 : y ∈ C.W μ 1) (d1 : C.d y = 0)
    (a1 : C.ann u y = 0) (a2 : C.ann v y = 0) (z2 : ∀ m ∈ C.W (μ - Pi.single u 1) 2, m = 0)
    (h0 : ∀ a, C.ann u a = 0 → C.d a ≠ y) : ¬ ((((C.cone u).cone u).cone v).cone v).Exact μ 1 := by
  intro H
  obtain ⟨y, hy, e⟩ := H ((((y, 0), (0, 0)), ((0, 0), (0, 0))), (((0, 0), (0, 0)), ((0, 0), (0, 0))))
    ⟨⟨⟨⟨h1, Submodule.zero_mem _⟩, Submodule.zero_mem _, Submodule.zero_mem _⟩,
      ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, Submodule.zero_mem _, Submodule.zero_mem _⟩,
      ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, Submodule.zero_mem _, Submodule.zero_mem _⟩,
      ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, Submodule.zero_mem _, Submodule.zero_mem _⟩
    (by simp [d1, a1, a2])
  obtain ⟨⟨⟨⟨a, b⟩, c, d⟩, ⟨e', f⟩, g, h⟩, ⟨⟨i, j⟩, k, l⟩, ⟨m, n⟩, p, q⟩ := y
  obtain ⟨⟨⟨⟨-, hb⟩, -⟩, -⟩, -⟩ := hy
  obtain rfl := z2 b hb
  simp at e
  obtain ⟨⟨⟨⟨e1, e2⟩, -⟩, -⟩, -⟩ := e
  exact h0 a e2 e1
end

section
variable {u v : V}

/-- The edge `u v`. -/
noncomputable abbrev edge (u v : V) : Cx K V := ((pt.addVertex v).addVertex u).addEdge u v

theorem edge_not_conc (huv : u ≠ v) :
    ¬ (((((edge u v : Cx K V).cone u).cone u).cone v).cone v).Conc (Pi.single u 1 + Pi.single v 1) := by
  set μ : V → ℤ := Pi.single u 1 + Pi.single v 1 with hμ
  have mu : μ u = 1 := by simp [hμ, huv]
  have mv : μ v = 1 := by simp [hμ, huv.symm]
  let o : (pt : Cx K V).M := (1 : K)
  have ho : o ≠ 0 := one_ne_zero (α := K)
  have hoW : ∀ ν : V → ℤ, ∀ l : ℤ, ν = 0 → l = 0 → o ∈ (pt : Cx K V).W ν l := by
    rintro ν l rfl rfl; simp [pt]; exact Submodule.mem_top
  -- the degree of an element of the edge complex is determined by few weights
  have z1 : ∀ m ∈ (edge u v : Cx K V).W (μ - Pi.single v 1 - Pi.single u 1) 1, m = 0 := by
    rintro ⟨⟨⟨a, b⟩, c, d⟩, ⟨e, f⟩, g, h⟩ ⟨⟨⟨ha, hb⟩, hc, hd⟩, ⟨he, hf⟩, hg, hh⟩
    have e0 : μ - Pi.single v 1 - Pi.single u 1 = 0 := by rw [hμ]; abel
    rw [e0] at ha hb hc hd he hf hg hh
    obtain rfl := pt_zero (by omega) ha
    obtain rfl := nonneg_pt (v := v) hb (by simp)
    obtain rfl := nonneg_pt (v := u) hc (by simp)
    obtain rfl := nonneg_pt (v := u) hd (by simp [huv])
    obtain rfl := nonneg_pt (v := u) he (by simp [huv])
    obtain rfl := nonneg_pt (v := u) hf (by simp [huv])
    obtain rfl := nonneg_pt (v := u) hg (by simp [huv])
    obtain rfl := nonneg_pt (v := u) hh (by simp [huv])
    rfl
  have z2 : ∀ m ∈ (edge u v : Cx K V).W (μ - Pi.single u 1) 2, m = 0 := by
    rintro ⟨⟨⟨a, b⟩, c, d⟩, ⟨e, f⟩, g, h⟩ ⟨⟨⟨ha, hb⟩, hc, hd⟩, ⟨he, hf⟩, hg, hh⟩
    have e0 : μ - Pi.single u 1 = Pi.single v 1 := by rw [hμ]; abel
    rw [e0] at ha hb hc hd he hf hg hh
    obtain rfl := pt_zero (by omega) ha
    obtain rfl := pt_zero (by omega) hb
    obtain rfl := nonneg_pt (v := u) hc (by simp [huv])
    obtain rfl := nonneg_pt (v := u) hd (by simp [huv])
    obtain rfl := nonneg_pt (v := u) he (by simp [huv])
    obtain rfl := nonneg_pt (v := u) hf (by simp [huv])
    obtain rfl := nonneg_pt (v := u) hg (by simp [huv])
    obtain rfl := nonneg_pt (v := u) hh (by simp [huv])
    rfl
  have n0 : ¬ (((((edge u v : Cx K V).cone u).cone u).cone v).cone v).Exact μ 0 := by
    refine cones_not_exact_zero (one := (((o, 0), (0, 0)), ((0, 0), (0, 0)))) ?_ ?_ ?_ ?_ z1 ?_
    · exact ⟨⟨⟨hoW _ _ (by rw [hμ]; abel) rfl, Submodule.zero_mem _⟩, Submodule.zero_mem _, Submodule.zero_mem _⟩,
        ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, Submodule.zero_mem _, Submodule.zero_mem _⟩
    · simp [huv, huv.symm]
    · simp [huv, huv.symm]
    · simp [huv, huv.symm]
    · exact fun h => ho (congrArg (fun z => z.1.1.1) h)
  have n1 : ¬ (((((edge u v : Cx K V).cone u).cone u).cone v).cone v).Exact μ 1 := by
    refine cones_not_exact_one (y := (((0, 0), (0, 0)), ((o, 0), (0, 0)))) ?_ ?_ ?_ ?_ z2 ?_
    · exact ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, Submodule.zero_mem _, Submodule.zero_mem _⟩,
        ⟨hoW _ _ (by rw [hμ]; abel) rfl, Submodule.zero_mem _⟩, Submodule.zero_mem _, Submodule.zero_mem _⟩
    · simp [huv, huv.symm]
    · simp [huv, huv.symm]
    · simp [huv, huv.symm]
    · rintro ⟨⟨⟨a0, a1⟩, a2, a3⟩, ⟨a4, a5⟩, a6, a7⟩ e2 e1
      simp [huv, huv.symm] at e2
      have r3 : a3 = 0 := e2.1.2
      subst r3
      have := congrArg (fun z => z.2.1.1) e1
      simp [huv, huv.symm] at this
      exact ho this.symm
  rintro ⟨κ, h⟩
  by_cases hκ : κ = 0
  · exact n1 (h 1 (by omega))
  · exact n0 (h 0 (Ne.symm hκ))
end

end Cx
end Granular
