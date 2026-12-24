import Granular.DogBone

/-!
# Granular forests: necessity

If two vertices of degree at least three of a forest are connected and have no common neighbour, the forest is not
granular. This holds over every field.
-/

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]
namespace Cx

/-! ### Shortening the path of a dog bone -/

section
variable {b : V}

theorem Conc.shift {C D : Cx K V} {μ ν : V → ℤ} (s : ℤ) (h : ∀ k, C.Exact μ k → D.Exact ν (k - s)) (H : C.Conc μ) :
    D.Conc ν := by
  obtain ⟨κ, H⟩ := H
  refine ⟨κ - s, fun k hk => ?_⟩
  have := h (k + s) (H _ (by omega))
  rwa [add_sub_cancel_right] at this

theorem Exact.congr {C : Cx K V} {μ ν : V → ℤ} {k : ℤ} (h : C.Exact μ k) (e : μ = ν) : C.Exact ν k := e ▸ h

theorem Conc.congr {C : Cx K V} {μ ν : V → ℤ} (h : C.Conc μ) (e : μ = ν) : C.Conc ν := e ▸ h

theorem three_like_edge {R : Cx K V} {a p q r : V} (hnd : [p, q, r].Nodup) (ha : a ∉ [p, q, r]) (hb : b ∉ [p, q, r])
    (hR : ∀ x ∈ [p, q, r], R.Free x) {μ₀ : V → ℤ} (hμ₀ : ∀ x ∈ [p, q, r], μ₀ x = 0) :
    ∃ μ : V → ℤ, (∀ x, x ∉ [p, q, r] → μ x = μ₀ x) ∧
      ((gr R [p, q, r] (pathE a [p, q, r] b)).Conc μ → (R.addEdge a b).Conc μ₀) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ha hb
  obtain ⟨⟨hpq, hpr⟩, hqr, -⟩ := hnd
  obtain ⟨hap, haq, har⟩ := ha
  obtain ⟨hbp, hbq, hbr⟩ := hb
  have fp := hR p (by simp)
  have fq := hR q (by simp)
  have fr := hR r (by simp)
  have ep := hμ₀ p (by simp)
  have eq := hμ₀ q (by simp)
  have er := hμ₀ r (by simp)
  have fp' : (gr R [r] [(r, b)]).Free p := gr_free fp (by simp [hpr]) (by simp [Ne.symm hpr, hbp])
  have fq' : (gr R [r] [(r, b)]).Free q := gr_free fq (by simp [hqr]) (by simp [Ne.symm hqr, hbq])
  refine ⟨μ₀ + Pi.single p 1 + Pi.single q 1 + Pi.single r 1, ?_, fun H => ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [hx.1, hx.2.1, hx.2.2]
  have e1 : Eqv (gr R [p, q, r] (pathE a [p, q, r] b)) (inner2 (gr R [r] [(r, b)]) a p q r) :=
    eqv_inner2 (by simp [pathE, Ne.symm hpr, hbp]) (by simp [pathE, Ne.symm hqr, hbq])
  have e2 : Eqv (inner1 (gr R [r] [(r, b)]) a p r) (inner2 R a p r b) :=
    (eqv_inner1 (X := R) (ps := [r]) (es := [(r, b)]) (by simp [Ne.symm hpr, hbp])).symm.trans
      (eqv_inner2 (X := R) (ps := []) (es := []) (by simp) (by simp))
  have s1 := (e1.conc_iff.1 H).shift 0 (fun k h => by
    rw [sub_zero]
    exact rule11_symm fp' fq' hpq hap haq (Ne.symm hpr) (Ne.symm hqr) (by simp [hpq, hpr, ep])
      (by simp [Ne.symm hpq, hqr, eq]) h)
  refine (e2.conc_iff.1 s1).shift 2 fun k h => ?_
  have := rule21_symm fp fr hpr hap har hbp hbr (by simp [hpq, hpr, ep])
    (by simp [Ne.symm hpr, Ne.symm hqr, er]) h
  exact this.congr (by abel)

/-- Weights on the inner vertices for which the path from `a` to `b` acts like a single edge. -/
theorem path_like_edge (n : ℕ) : ∀ (R : Cx K V) (ps : List V) (a : V), ps.length = n → n ≠ 1 → ps.Nodup → a ∉ ps →
    b ∉ ps → (∀ p ∈ ps, R.Free p) → ∀ μ₀ : V → ℤ, (∀ p ∈ ps, μ₀ p = 0) →
    ∃ μ : V → ℤ, (∀ x, x ∉ ps → μ x = μ₀ x) ∧
      ((gr R ps (pathE a ps b)).Conc μ → (R.addEdge a b).Conc μ₀) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R ps a hn h1 hnd ha hb hR μ₀ hμ₀
  match ps, hn, hnd, ha, hb, hR, hμ₀ with
  | [], _, _, _, _, _, _ => exact ⟨μ₀, fun _ _ => rfl, id⟩
  | [_], hn, _, _, _, _, _ => exact (h1 (by simpa using hn.symm)).elim
  | p :: q :: ps, hn, hnd, ha, hb, hR, hμ₀ =>
    by_cases hl : ps.length = 1
    · -- three inner vertices, treated above
      match ps, hl with
      | [r], _ => exact three_like_edge hnd ha hb hR hμ₀
    · obtain ⟨c, es, hE, hc, hes⟩ := pathE_split b ps
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ha hb
      obtain ⟨⟨hpq, hpps⟩, hqps, hps⟩ := hnd
      obtain ⟨hap, haq, haps⟩ := ha
      obtain ⟨hbp, hbq, hbps⟩ := hb
      have hcp : c ≠ p := by rintro rfl; exact hc.elim (Ne.symm hbp) hpps
      have hcq : c ≠ q := by rintro rfl; exact hc.elim (Ne.symm hbq) hqps
      have ep : ∀ e ∈ es, e.1 ≠ p ∧ e.2 ≠ p := fun e he =>
        ⟨by rintro h; have := (hes e he).1; rw [h] at this; exact this.elim (Ne.symm hbp) hpps,
         by rintro h; have := (hes e he).2; rw [h] at this; exact this.elim (Ne.symm hbp) hpps⟩
      have eq : ∀ e ∈ es, e.1 ≠ q ∧ e.2 ≠ q := fun e he =>
        ⟨by rintro h; have := (hes e he).1; rw [h] at this; exact this.elim (Ne.symm hbq) hqps,
         by rintro h; have := (hes e he).2; rw [h] at this; exact this.elim (Ne.symm hbq) hqps⟩
      have fp : (gr R ps es).Free p := gr_free (hR p (by simp)) hpps ep
      have fq : (gr R ps es).Free q := gr_free (hR q (by simp)) hqps eq
      obtain ⟨μ, h2, h3⟩ := ih ps.length (by simp at hn; omega) R ps a rfl hl hps haps hbps
        (fun x hx => hR x (by simp [hx])) μ₀ (fun x hx => hμ₀ x (by simp [hx]))
      have mp : μ p = 0 := by rw [h2 p hpps, hμ₀ p (by simp)]
      have mq : μ q = 0 := by rw [h2 q hqps, hμ₀ q (by simp)]
      refine ⟨μ + Pi.single p 1 + Pi.single q 1 + Pi.single q 1, ?_, fun H => h3 ?_⟩
      · intro x hx
        simp only [List.mem_cons, not_or] at hx
        simp [hx.1, hx.2.1, h2 x hx.2.2]
      have e2 : Eqv (gr R (p :: q :: ps) (pathE a (p :: q :: ps) b)) (inner2 (gr R ps es) a p q c) := by
        rw [pathE, pathE, hE q]; exact eqv_inner2 ep eq
      rw [hE a]
      refine (e2.conc_iff.1 H).shift 2 fun k h => ?_
      have := rule12_symm fp fq hpq hap haq hcp hcq (by simp [hpq, mp]) (by simp [Ne.symm hpq, mq]) h
      exact this.congr (by abel)

end

/-- Complexes of graphs can be built in two steps. -/
theorem gr_nest {C : Cx K V} {vs₀ ps : List V} {es₀ : List (V × V)} (h : ∀ e ∈ es₀, e.1 ∉ ps ∧ e.2 ∉ ps)
    (es : List (V × V)) : Eqv (gr (gr C vs₀ es₀) ps es) (gr C (ps ++ vs₀) (es ++ es₀)) := by
  induction es with
  | cons e es ih => exact ih.addEdge _ _
  | nil =>
    induction ps with
    | nil => exact Eqv.refl _
    | cons p ps ih =>
      refine ((ih fun e he => ?_).addVertex p).trans (gr_move fun e he => ?_).symm
      · have := h e he; simp only [List.mem_cons, not_or] at this; exact ⟨this.1.2, this.2.2⟩
      · have := h e he; simp only [List.mem_cons, not_or] at this; exact ⟨this.1.1, this.2.1⟩

theorem gr_hang {C : Cx K V} {vs : List V} {es : List (V × V)} {p r : V} (h : ∀ e ∈ es, e.1 ≠ p ∧ e.2 ≠ p) :
    Eqv (gr C (p :: vs) ((p, r) :: es)) ((gr C vs es).hang p r) := (gr_move h).addEdge p r

theorem gr_add_edge (C : Cx K V) (vs : List V) (es : List (V × V)) (a b : V) :
    (gr C vs es).addEdge a b = gr C vs ((a, b) :: es) := rfl

theorem gr_hang_two {C : Cx K V} {vs : List V} {es : List (V × V)} {p q r s : V} (h1 : ∀ e ∈ (q, s) :: es, e.1 ≠ p ∧ e.2 ≠ p) (h : ∀ e ∈ es, e.1 ≠ q ∧ e.2 ≠ q) :
    Eqv (gr C (p :: q :: vs) ((p, r) :: (q, s) :: es)) (((gr C vs es).hang q s).hang p r) :=
  Eqv.trans (gr_hang h1) (Eqv.hang p r (gr_hang h))

theorem gr_hang_four {C : Cx K V} {vs : List V} {es : List (V × V)} {x₁ x₂ y₁ y₂ u v : V} (h1 : ∀ e ∈ (x₂, u) :: (y₁, v) :: (y₂, v) :: es, e.1 ≠ x₁ ∧ e.2 ≠ x₁)
    (h2 : ∀ e ∈ (y₁, v) :: (y₂, v) :: es, e.1 ≠ x₂ ∧ e.2 ≠ x₂) (h3 : ∀ e ∈ (y₂, v) :: es, e.1 ≠ y₁ ∧ e.2 ≠ y₁)
    (h4 : ∀ e ∈ es, e.1 ≠ y₂ ∧ e.2 ≠ y₂) :
    Eqv (gr C (x₁ :: x₂ :: y₁ :: y₂ :: vs) ((x₁, u) :: (x₂, u) :: (y₁, v) :: (y₂, v) :: es))
      (((((gr C vs es).hang y₂ v).hang y₁ v).hang x₂ u).hang x₁ u) :=
  (gr_hang_two h1 h2).trans (((gr_hang_two h3 h4).hang x₂ u).hang x₁ u)

theorem conc_four {C : Cx K V} {x₁ x₂ y₁ y₂ u v : V} {μ : V → ℤ} (a : ¬ x₁ = u) (b : ¬ x₂ = u) (c : ¬ y₁ = u) (c' : ¬ y₁ = v)
    (d : ¬ y₂ = u) (d' : ¬ y₂ = v) (H : ((((C.hang y₂ v).hang y₁ v).hang x₂ u).hang x₁ u).Conc μ) :
    ((((C.cone u).cone u).cone v).cone v).Conc
      (μ - Pi.single x₁ 1 - Pi.single x₂ 1 - Pi.single y₁ 1 - Pi.single y₂ 1) := by
  have s1 := conc_leaf (X := ((C.hang y₂ v).hang y₁ v).hang x₂ u) (ws := []) (by simp) (Ne.symm a) H
  have s2 := conc_leaf (X := (C.hang y₂ v).hang y₁ v) (ws := [u]) (by simp [b]) (Ne.symm b) s1
  have s3 := conc_leaf (X := C.hang y₂ v) (ws := [u, u]) (by simp [c]) (Ne.symm c') s2
  exact conc_leaf (X := C) (ws := [v, u, u]) (by simp [d, d']) (Ne.symm d') s3

section
variable {u v x₁ x₂ y₁ y₂ : V} {ps : List V}

/-- The dog bone with a path of one edge. -/
theorem dog_bone_short (h : [x₁, x₂, y₁, y₂, u, v].Nodup) :
    ¬ ((gr (pt : Cx K V) [x₁, x₂, y₁, y₂, u, v] [(x₁, u), (x₂, u), (y₁, v), (y₂, v)]).addEdge u v).Conc
      (Pi.single x₁ 1 + Pi.single x₂ 1 + Pi.single y₁ 1 + Pi.single y₂ 1 + Pi.single u 1 + Pi.single v 1) := by
  intro H
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b2, b3, b4, b5⟩, ⟨c3, c4, c5⟩, ⟨d4, d5⟩, huv, -⟩ := h
  have p1 : [(u, v), (x₁, u), (x₂, u), (y₁, v), (y₂, v)].Perm [(x₁, u), (x₂, u), (y₁, v), (y₂, v), (u, v)] :=
    (List.perm_append_singleton (u, v) [(x₁, u), (x₂, u), (y₁, v), (y₂, v)]).symm
  have q1 : Eqv ((gr (pt : Cx K V) [x₁, x₂, y₁, y₂, u, v] [(x₁, u), (x₂, u), (y₁, v), (y₂, v)]).addEdge u v)
      (gr (pt : Cx K V) [x₁, x₂, y₁, y₂, u, v] [(x₁, u), (x₂, u), (y₁, v), (y₂, v), (u, v)]) := by
    rw [gr_add_edge]; exact gr_perm_edges p1
  have q2 : Eqv (gr (pt : Cx K V) [x₁, x₂, y₁, y₂, u, v] [(x₁, u), (x₂, u), (y₁, v), (y₂, v), (u, v)])
      ((((((gr (pt : Cx K V) [u, v] [(u, v)]).hang y₂ v).hang y₁ v).hang x₂ u).hang x₁ u)) :=
    gr_hang_four (by simp [Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5])
      (by simp [Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm b5]) (by simp [Ne.symm c3, Ne.symm c4, Ne.symm c5])
      (by simp [Ne.symm d4, Ne.symm d5])
  have E := (q1.trans q2).conc_iff.1 H
  have s4 := conc_four a4 b4 c4 c5 d4 d5 E
  exact edge_not_conc (K := K) huv (s4.congr (by abel))

/-- The dog bone: a path from `u` to `v` with inner vertices `ps`, two leaves at `u`, two leaves at `v`. -/
theorem dog_bone (hnd : (ps ++ [x₁, x₂, y₁, y₂, u, v]).Nodup) (hl : ps.length ≠ 1) :
    ∃ μ : V → ℤ, (∀ x, x ∉ ps ++ [x₁, x₂, y₁, y₂, u, v] → μ x = 0) ∧
      ¬ (gr (pt : Cx K V) (ps ++ [x₁, x₂, y₁, y₂, u, v])
        (pathE u ps v ++ [(x₁, u), (x₂, u), (y₁, v), (y₂, v)])).Conc μ := by
  obtain ⟨hps, h6, hdis⟩ := List.nodup_append.1 hnd
  have hd : ∀ x ∈ [x₁, x₂, y₁, y₂, u, v], x ∉ ps := fun x hx hx' => hdis x hx' x hx rfl
  set μ₀ : V → ℤ := Pi.single x₁ 1 + Pi.single x₂ 1 + Pi.single y₁ 1 + Pi.single y₂ 1 + Pi.single u 1 + Pi.single v 1
    with hμ₀
  have h0 : ∀ x, x ∉ [x₁, x₂, y₁, y₂, u, v] → μ₀ x = 0 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [hμ₀, hx]
  have hE0 : ∀ p ∈ ps, ∀ e ∈ [(x₁, u), (x₂, u), (y₁, v), (y₂, v)], e.1 ≠ p ∧ e.2 ≠ p := by
    intro p hp e he
    have hd' : ∀ x ∈ [x₁, x₂, y₁, y₂, u, v], x ≠ p := fun x hx h => hd x hx (h ▸ hp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨hd' _ (by simp), hd' _ (by simp)⟩
  obtain ⟨μ, h1, h2⟩ := path_like_edge (b := v) ps.length
    (gr (pt : Cx K V) [x₁, x₂, y₁, y₂, u, v] [(x₁, u), (x₂, u), (y₁, v), (y₂, v)]) ps u rfl hl hps
    (hd u (by simp)) (hd v (by simp))
    (fun p hp => gr_free (free_pt p) (fun h => hd p h hp) (hE0 p hp)) μ₀ (fun p hp => h0 p fun h => hd p h hp)
  refine ⟨μ, fun x hx => ?_, fun H => ?_⟩
  · simp only [List.mem_append, not_or] at hx
    rw [h1 x hx.1, h0 x hx.2]
  have hE1 : ∀ e ∈ [(x₁, u), (x₂, u), (y₁, v), (y₂, v)], e.1 ∉ ps ∧ e.2 ∉ ps := fun e he =>
    ⟨fun h => (hE0 _ h e he).1 rfl, fun h => (hE0 _ h e he).2 rfl⟩
  have H1 := h2 ((gr_nest (C := (pt : Cx K V)) (vs₀ := [x₁, x₂, y₁, y₂, u, v]) hE1 (pathE u ps v)).conc_iff.2 H)
  exact dog_bone_short h6 H1

end

/-! ### Necessity in forests -/

section comb
open SimpleGraph
variable {H T : SimpleGraph V} {u v : V}

omit [DecidableEq V] in
theorem _root_.Granular.Big.two (h : Big H u) (z : V) : ∃ x y, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ H.Adj u x ∧ H.Adj u y := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := h
  by_cases h1 : a = z
  · subst h1; exact ⟨b, c, hbc, hab.symm, hac.symm, hb, hc⟩
  by_cases h2 : b = z
  · subst h2; exact ⟨a, c, hac, h1, hbc.symm, ha, hc⟩
  · exact ⟨a, b, hab, h1, h2, ha, hb⟩

omit [DecidableEq V] in
theorem adj_of_reachable (hH : H.IsAcyclic) (hT : T ≤ H) (h : T.Reachable u v) (ha : H.Adj u v) : T.Adj u v := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  have hu := congrArg Subtype.val ((hH.subsingleton_path u v).elim ⟨p.mapLe hT, hp.mapLe hT⟩
    ⟨Walk.cons ha Walk.nil, by simp [ha.ne]⟩)
  have he : p.edges = [s(u, v)] := by
    rw [← Walk.edges_mapLe_eq_edges hT p, show p.mapLe hT = _ from hu]; simp
  exact p.adj_of_mem_edges (by simp [he])

omit [DecidableEq V] in
theorem interior : ∀ {u v : V} (p : H.Walk u v), p.IsPath → u ≠ v →
    ∃ ps : List V, p.support = u :: (ps ++ [v]) ∧ p.edges = (pathE u ps v).map fun e => s(e.1, e.2)
  | _, _, .nil, _, h => (h rfl).elim
  | u, v, .cons (v := w) h p, hp, _ => by
    have hp' := ((Walk.cons_isPath_iff _ _).1 hp).1
    by_cases hw : w = v
    · subst hw
      obtain rfl := (Walk.isPath_iff_nil.1 hp').eq_nil
      exact ⟨[], by simp, by simp [pathE]⟩
    · obtain ⟨ps, h1, h2⟩ := interior p hp' hw
      exact ⟨w :: ps, by simp [h1], by simp [h2, pathE]⟩

end comb
end Cx
end Granular
