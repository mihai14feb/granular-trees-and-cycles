import Granular.CycleGraph
import Granular.Transfer
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Matrix.Mul

/-!
# The degree of the homology of paths

A path is built up by adding leaves. The three rows of the transfer matrices belong to the path itself, to the path with the
weight of its first vertex lowered by one, and to the path with one more leaf of weight one at its first vertex. In every
weight the corresponding entry of the product is zero or a power of the variable, and the exponent is the degree in which the
homology lives.
-/

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]
namespace Cx
open Polynomial Matrix

/-! ### Adding a leaf -/

section rules
variable {X : Cx K V} {u w : V} {μ : V → ℤ} {κ : ℤ}

theorem leaf0 (hu : X.Free u) (hw : w ≠ u) (e : μ u = 0) (h : X.At μ κ) : (X.hang u w).At μ κ :=
  fun k hk => exact_of_str_zero (u := u) (hang_zero hu hw le_rfl e (h k hk))

theorem leaf1 (hu : X.Free u) (hw : w ≠ u) (e : μ u = 1) (h : (X.cone w).At (μ - Pi.single u 1) κ) :
    (X.hang u w).At μ (κ + 1) :=
  fun k hk => exact_of_str_zero (u := u) (hang_leaf hu hw rfl e (h (k - 1) (by omega)))

theorem leaf2 (hu : X.Free u) (hw : w ≠ u) (e : μ u = 2)
    (h : X.At (μ - Pi.single u 1 - Pi.single u 1 - Pi.single w 1) κ) : (X.hang u w).At μ (κ + 2) :=
  fun k hk => exact_of_str_zero (u := u) (hang_top' hu hw (t := 0) (by simpa using e) (by simp)
    (h.exact (k := k - 1 - 1) (by omega) (by simp) rfl))

theorem exact_leg {k : ℤ} (h : ((X.hang u w).str 1 u).Exact μ k) : ((X.hang u w).cone u).Exact μ k := by
  refine exact_cones (a := 1) (fun m h1 h2 => ?_) fun i hi => ?_
  · obtain rfl : m = 1 := by omega
    simp
  · obtain rfl : i = 0 := by omega
    rw [show ((1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) = 1 by norm_num, show μ - Pi.single u ((0 : ℕ) : ℤ) = μ by simp]
    exact h

theorem leg0 (hu : X.Free u) (hw : w ≠ u) (e : μ u = 0) (h : X.At μ κ) : ((X.hang u w).cone u).At μ κ :=
  fun k hk => exact_leg (hang_zero hu hw (by omega) e (h k hk))

theorem leg1 (hu : X.Free u) (hw : w ≠ u) (e : μ u = 1) (h : X.At (μ - Pi.single u 1 - Pi.single w 1) κ) :
    ((X.hang u w).cone u).At μ (κ + 1) :=
  fun k hk => exact_leg (hang_one hu hw le_rfl e (h (k - 1) (by omega)))

theorem leg2 (hu : X.Free u) (hw : w ≠ u) (e : μ u = 2) (h : X.At (μ - Pi.single u 1 - Pi.single u 1) κ) :
    ((X.hang u w).cone u).At μ (κ + 1) :=
  fun k hk => exact_leg (hang_top hu hw (t := 0) (by simpa using e) (by simp)
    (h.exact (k := k - 1) (by omega) (by simp) rfl))

theorem leg3 (hu : X.Free u) (hw : w ≠ u) (e : μ u = 3)
    (h : X.At (μ - Pi.single u 1 - Pi.single u 1 - Pi.single u 1 - Pi.single w 1) κ) :
    ((X.hang u w).cone u).At μ (κ + 2) :=
  fun k hk => exact_leg (hang_top' hu hw (t := 1) (by simpa using e) (by simp)
    (h.exact (k := k - 1 - 1) (by omega) (by simp) rfl))
end rules

/-! ### Degrees as exponents -/

/-- The exponents that occur in `P`, lowered by `c`, are degrees in which the homology of weight `μ` lives. -/
def Deg (C : Cx K V) (μ : V → ℤ) (P : ℤ[X]) (c : ℤ) : Prop := ∀ d : ℕ, P.coeff d ≠ 0 → C.At μ (d - c)

theorem deg_zero {C : Cx K V} {μ : V → ℤ} {c : ℤ} : C.Deg μ 0 c := fun _ h => (h (coeff_zero _)).elim

theorem Deg.shift {C D : Cx K V} {μ ν : V → ℤ} {P : ℤ[X]} {c : ℤ} (i : ℕ) (h : D.Deg ν P c)
    (H : ∀ κ, D.At ν κ → C.At μ (κ + i)) : C.Deg μ (X ^ i * P) c := by
  intro d hd
  rw [coeff_X_pow_mul'] at hd
  split_ifs at hd with hi
  · have := H _ (h _ hd)
    rwa [show ((d - i : ℕ) : ℤ) - c + i = d - c by push_cast [hi]; ring] at this
  · exact (hd rfl).elim

theorem Deg.shift0 {C D : Cx K V} {μ ν : V → ℤ} {P : ℤ[X]} {c : ℤ} (h : D.Deg ν P c)
    (H : ∀ κ, D.At ν κ → C.At μ κ) : C.Deg μ P c := fun d hd => H _ (h d hd)

theorem Deg.shift1 {C D : Cx K V} {μ ν : V → ℤ} {P : ℤ[X]} {c : ℤ} (h : D.Deg ν P c)
    (H : ∀ κ, D.At ν κ → C.At μ (κ + 1)) : C.Deg μ (X * P) c := by
  have := h.shift 1 (by exact_mod_cast H); rwa [pow_one] at this

/-! ### Paths -/

/-- The first vertex of the path `ps, a`. -/
def hd (a : V) : List V → V
  | [] => a
  | b :: _ => b

/-- The complex of the path `ps, a`. -/
noncomputable def pth (a : V) : List V → Cx K V
  | [] => (pt : Cx K V).addVertex a
  | b :: ps => (pth a ps).hang b (hd a ps)

omit [DecidableEq V] in
@[simp] theorem hd_nil (a : V) : hd a [] = a := rfl

omit [DecidableEq V] in
@[simp] theorem hd_cons (a b : V) (ps : List V) : hd a (b :: ps) = b := rfl

omit [DecidableEq V] in
theorem hd_ne {a b : V} {ps : List V} (hab : b ≠ a) (hb : b ∉ ps) : hd a ps ≠ b := by
  cases ps with
  | nil => exact hab.symm
  | cons c cs => rintro rfl; exact hb (by simp [hd])

theorem pth_free {a b : V} : ∀ {ps : List V}, b ≠ a → b ∉ ps → (pth (K := K) a ps).Free b
  | [], hab, _ => (free_pt b).addVertex hab
  | c :: cs, hab, hb => by
    simp only [List.mem_cons, not_or] at hb
    exact (pth_free hab hb.2).hang hb.1 (hd_ne hab hb.2).symm

theorem mv0 (v : Fin 3 → ℤ[X]) : letter 0 *ᵥ v = ![v 0, 0, v 0] := by
  rw [letter_zero]; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
theorem mv1 (v : Fin 3 → ℤ[X]) : letter 1 *ᵥ v = ![X * v 2, v 0, X * v 1] := by
  rw [letter_one]; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
theorem mv2 (v : Fin 3 → ℤ[X]) : letter 2 *ᵥ v = ![X ^ 2 * v 1, X * v 2, X * v 0] := by
  rw [letter_two]; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
theorem mv3 (v : Fin 3 → ℤ[X]) : letter 3 *ᵥ v = ![0, X ^ 2 * v 1, X ^ 2 * v 1] := by
  rw [letter_three]; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The three statements for the path `ps, a`, whose last vertex has its weight lowered by `α`. -/
def Three (a : V) (α : V → ℤ) (c : ℤ) (ps : List V) (μ : V → ℤ) (v : Fin 3 → ℤ[X]) : Prop :=
  (pth (K := K) a ps).Deg (μ - α) (v 0) c ∧ (pth (K := K) a ps).Deg (μ - α - Pi.single (hd a ps) 1) (v 1) c ∧
    ((pth (K := K) a ps).cone (hd a ps)).Deg (μ - α) (v 2) c

theorem path_deg {a : V} {α : V → ℤ} {c : ℤ} {e : Fin 3 → ℤ[X]} (hα : ∀ x, x ≠ a → α x = 0)
    (base : ∀ μ, Three (K := K) a α c [] μ (letter (μ a) *ᵥ e)) : ∀ ps : List V, a ∉ ps → ps.Nodup → ∀ μ,
    Three (K := K) a α c ps μ (word ((ps ++ [a]).map μ) *ᵥ e)
  | [], _, _, μ => by simpa using base μ
  | b :: ps, ha, hn, μ => by
    simp only [List.mem_cons, not_or, List.nodup_cons] at ha hn
    have hba : b ≠ a := Ne.symm ha.1
    have hw : hd a ps ≠ b := hd_ne hba hn.1
    have hf : (pth (K := K) a ps).Free b := pth_free hba hn.1
    have IH : ∀ ν : V → ℤ, (∀ x, x ≠ b → ν x = μ x) → Three (K := K) a α c ps ν (word ((ps ++ [a]).map μ) *ᵥ e) := by
      intro ν hν
      have := path_deg hα base ps ha.2 hn.2 ν
      rwa [List.map_congr_left (g := μ) fun x hx => hν x ?_] at this
      rintro rfl
      rcases List.mem_append.1 hx with hx | hx
      · exact hn.1 hx
      · exact hba (by simpa using hx)
    rw [List.cons_append, List.map_cons, word_cons, ← Matrix.mulVec_mulVec]
    generalize word ((ps ++ [a]).map μ) *ᵥ e = v at IH ⊢
    have hαb := hα b hba
    have I0 := IH μ fun _ _ => rfl
    have I1 := IH (μ - Pi.single b 1) fun x hx => by simp [hx]
    have I2 := IH (μ - Pi.single b 1 - Pi.single b 1) fun x hx => by simp [hx]
    have I3 := IH (μ - Pi.single b 1 - Pi.single b 1 - Pi.single b 1) fun x hx => by simp [hx]
    have c1 : μ - Pi.single b 1 - α = μ - α - Pi.single b 1 := by abel
    have c2 : μ - Pi.single b 1 - Pi.single b 1 - α = μ - α - Pi.single b 1 - Pi.single b 1 := by abel
    have c3 : μ - Pi.single b 1 - Pi.single b 1 - Pi.single b 1 - α =
      μ - α - Pi.single b 1 - Pi.single b 1 - Pi.single b 1 := by abel
    rw [Three, c1] at I1
    rw [Three, c2] at I2
    rw [Three, c3] at I3
    by_cases h0 : μ b = 0
    · rw [h0, mv0]
      exact ⟨I0.1.shift0 fun κ => leaf0 hf hw (by simp [h0, hαb]), deg_zero,
        I0.1.shift0 fun κ => leg0 hf hw (by simp [h0, hαb])⟩
    by_cases h1 : μ b = 1
    · rw [h1, mv1]
      exact ⟨I1.2.2.shift1 fun κ => leaf1 hf hw (by simp [h1, hαb]), I1.1.shift0 fun κ => leaf0 hf hw (by simp [h1, hαb]),
        I1.2.1.shift1 fun κ => leg1 hf hw (by simp [h1, hαb])⟩
    by_cases h2 : μ b = 2
    · rw [h2, mv2]
      exact ⟨I2.2.1.shift 2 fun κ => leaf2 hf hw (by simp [h2, hαb]),
        I2.2.2.shift1 fun κ => leaf1 hf hw (by simp [h2, hαb]), I2.1.shift1 fun κ => leg2 hf hw (by simp [h2, hαb])⟩
    by_cases h3 : μ b = 3
    · rw [h3, mv3]
      exact ⟨deg_zero, I3.2.1.shift 2 fun κ => leaf2 hf hw (by simp [h3, hαb]),
        I3.2.1.shift 2 fun κ => leg3 hf hw (by simp [h3, hαb])⟩
    · rw [letter_out h0 h1 h2 h3, Matrix.zero_mulVec]
      exact ⟨deg_zero, deg_zero, deg_zero⟩

/-! ### The two kinds of ends -/

theorem vert_at (a : V) (μ : V → ℤ) : ((pt : Cx K V).addVertex a).At μ (μ a) := by
  intro k hk
  rintro ⟨m0, m1⟩ ⟨h0, h1⟩ -
  obtain rfl := pt_zero (by rintro ⟨rfl, rfl⟩; exact hk rfl) h0
  obtain rfl := pt_zero (by rintro ⟨h, h'⟩; have := congrFun h a; simp at this; omega) h1
  exact ⟨0, Submodule.zero_mem _, map_zero _⟩

theorem vert_cone_at {a : V} {μ : V → ℤ} {l : ℤ} (h0 : μ a = 0 → l = 0) (h2 : μ a = 2 → l = 1) :
    (((pt : Cx K V).addVertex a).cone a).At μ l := by
  refine cone_vertex_at (κ := 0) (free_pt a) ?_ h0 h2
  intro k hk z hz _
  exact ⟨0, Submodule.zero_mem _, by rw [map_zero, pt_zero (fun h => hk h.2) hz]⟩

/-- The end vector of a path. -/
noncomputable def end0 : Fin 3 → ℤ[X] := ![1, 0, 1]
/-- The end vector of a path next to a vertex of weight three. -/
noncomputable def end3 : Fin 3 → ℤ[X] := ![0, X ^ 2, X ^ 2]

theorem deg_pow {C : Cx K V} {μ : V → ℤ} {c l : ℤ} (i : ℕ) (h : C.At μ l) (e : (i : ℤ) - c = l) : C.Deg μ (X ^ i) c := by
  intro d hd
  rw [coeff_X_pow] at hd
  split_ifs at hd with h'
  · rw [h', e]; exact h
  · exact (hd rfl).elim

theorem deg_one {C : Cx K V} {μ : V → ℤ} {c l : ℤ} (h : C.At μ l) (e : -c = l) : C.Deg μ 1 c := by
  simpa using deg_pow 0 h (by simpa using e)

theorem deg_X {C : Cx K V} {μ : V → ℤ} {c l : ℤ} (h : C.At μ l) (e : 1 - c = l) : C.Deg μ X c := by
  simpa using deg_pow 1 h (by simpa using e)

theorem base0 (a : V) (μ : V → ℤ) : Three (K := K) a 0 0 [] μ (letter (μ a) *ᵥ end0) := by
  have A := vert_at (K := K) a (μ - 0)
  have B := vert_at (K := K) a (μ - 0 - Pi.single a 1)
  unfold Three
  by_cases h0 : μ a = 0
  · rw [h0, mv0]
    exact ⟨deg_one A (by simp [h0]), deg_zero, deg_one (vert_cone_at (l := 0) (by simp) (by simp [h0])) (by simp)⟩
  by_cases h1 : μ a = 1
  · rw [h1, mv1]
    refine ⟨?_, deg_one B (by simp [h1]), ?_⟩
    · change Deg _ _ (X * 1) _
      rw [mul_one]; exact deg_X A (by simp [h1])
    · change Deg _ _ (X * 0) _
      rw [mul_zero]; exact deg_zero
  by_cases h2 : μ a = 2
  · rw [h2, mv2]
    refine ⟨?_, ?_, ?_⟩
    · change Deg _ _ (X ^ 2 * 0) _
      rw [mul_zero]; exact deg_zero
    · change Deg _ _ (X * 1) _
      rw [mul_one]; exact deg_X B (by simp [h2])
    · change Deg _ _ (X * 1) _
      rw [mul_one]; exact deg_X (vert_cone_at (l := 1) (by simp [h2]) (by simp)) (by simp)
  by_cases h3 : μ a = 3
  · rw [h3, mv3]
    refine ⟨deg_zero, ?_, ?_⟩ <;>
    · change Deg _ _ (X ^ 2 * 0) _
      rw [mul_zero]; exact deg_zero
  · rw [letter_out h0 h1 h2 h3, Matrix.zero_mulVec]; exact ⟨deg_zero, deg_zero, deg_zero⟩

theorem base3 (a : V) (μ : V → ℤ) : Three (K := K) a (Pi.single a 1) 3 [] μ (letter (μ a) *ᵥ end3) := by
  have A := vert_at (K := K) a (μ - Pi.single a 1)
  have B := vert_at (K := K) a (μ - Pi.single a 1 - Pi.single a 1)
  have e3 : (X : ℤ[X]) * X ^ 2 = X ^ 3 := by ring
  have e4 : (X : ℤ[X]) ^ 2 * X ^ 2 = X ^ 4 := by ring
  unfold Three
  by_cases h0 : μ a = 0
  · rw [h0, mv0]; exact ⟨deg_zero, deg_zero, deg_zero⟩
  by_cases h1 : μ a = 1
  · rw [h1, mv1]
    refine ⟨?_, deg_zero, ?_⟩
    · change Deg _ _ (X * X ^ 2) _
      rw [e3]; exact deg_pow 3 A (by simp [h1])
    · change Deg _ _ (X * X ^ 2) _
      rw [e3]; exact deg_pow 3 (vert_cone_at (l := 0) (by simp) (by simp [h1])) (by simp)
  by_cases h2 : μ a = 2
  · rw [h2, mv2]
    refine ⟨?_, ?_, ?_⟩
    · change Deg _ _ (X ^ 2 * X ^ 2) _
      rw [e4]; exact deg_pow 4 A (by simp [h2])
    · change Deg _ _ (X * X ^ 2) _
      rw [e3]; exact deg_pow 3 B (by simp [h2])
    · change Deg _ _ (X * 0) _
      rw [mul_zero]; exact deg_zero
  by_cases h3 : μ a = 3
  · rw [h3, mv3]
    refine ⟨deg_zero, ?_, ?_⟩
    · change Deg _ _ (X ^ 2 * X ^ 2) _
      rw [e4]; exact deg_pow 4 B (by simp [h3])
    · change Deg _ _ (X ^ 2 * X ^ 2) _
      rw [e4]; exact deg_pow 4 (vert_cone_at (l := 1) (by simp [h3]) (by simp)) (by simp)
  · rw [letter_out h0 h1 h2 h3, Matrix.zero_mulVec]; exact ⟨deg_zero, deg_zero, deg_zero⟩

/-! ### Cutting a cycle -/

theorem trace_zero (W : Matrix (Fin 3) (Fin 3) ℤ[X]) : (letter 0 * W).trace = (W *ᵥ end0) 0 := by
  rw [letter_zero, Matrix.trace_fin_three]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, end0]

theorem trace_three (W : Matrix (Fin 3) (Fin 3) ℤ[X]) : (letter 3 * W).trace = (W *ᵥ end3) 1 := by
  rw [letter_three, Matrix.trace_fin_three]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, end3]
  ring

omit [DecidableEq V] in
theorem pathE_mem (a : V) : ∀ (ps : List V) (x : V), ∀ e ∈ pathE x ps a, (e.1 = x ∨ e.1 ∈ ps) ∧ (e.2 = a ∨ e.2 ∈ ps)
  | [], x, e, he => by simp only [pathE, List.mem_singleton] at he; subst he; simp
  | p :: ps, x, e, he => by
    rcases List.mem_cons.1 he with rfl | he
    · simp
    · have := pathE_mem a ps p e he
      simp only [List.mem_cons]; tauto

/-- The complex of the path as a list of vertices and edges. -/
theorem gr_pth {a b : V} : ∀ {ps : List V}, b ≠ a → b ∉ ps → a ∉ ps → ps.Nodup →
    Eqv (gr ((pt : Cx K V).addVertex a) (b :: ps) (pathE b ps a)) (pth a (b :: ps))
  | [], _, _, _, _ => Eqv.refl _
  | c :: cs, hba, hb, ha, hn => by
    simp only [List.mem_cons, not_or, List.nodup_cons] at hb ha hn
    have ih := gr_pth (Ne.symm ha.1) hn.1 ha.2 hn.2
    rw [pathE, gr_edge]
    refine ((gr_move fun e he => ?_).trans (ih.addVertex b)).addEdge b c
    have := pathE_mem a cs c e he
    constructor
    · rintro rfl; exact this.1.elim hb.1 hb.2
    · rintro rfl; exact this.2.elim hba hb.2

/-- A cycle through `a` with inner vertices `p, ps`, where the weight of `p` is `0` or `3`. -/
theorem arc_deg {a p : V} {ps : List V} {μ : V → ℤ} (hnd : (a :: p :: ps).Nodup) (h : μ p = 0 ∨ μ p = 3) :
    (gr ((pt : Cx K V).addVertex a) (p :: ps) (pathE a (p :: ps) a)).Deg μ (word ((p :: ps ++ [a]).map μ)).trace 0 := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hap, haps⟩, hpps, hps⟩ := hnd
  have hh : hd a ps ≠ p := hd_ne (Ne.symm hap) hpps
  have fp : (pth (K := K) a ps).Free p := pth_free (Ne.symm hap) hpps
  have e1 : Eqv (gr ((pt : Cx K V).addVertex a) (p :: ps) (pathE a (p :: ps) a)) (inner1 (pth a ps) a p (hd a ps)) := by
    cases ps with
    | nil => exact Eqv.refl _
    | cons q qs =>
      simp only [List.mem_cons, not_or, List.nodup_cons] at haps hpps hps
      rw [pathE, pathE]
      refine (eqv_inner1 fun e he => ?_).trans
        ((((gr_pth (Ne.symm haps.1) hps.1 haps.2 hps.2).addVertex p).addEdge p q).addEdge a p)
      have := pathE_mem a qs q e he
      constructor
      · rintro rfl; exact this.1.elim hpps.1 hpps.2
      · rintro rfl; exact this.2.elim (Ne.symm hap) hpps.2
  have red : ∀ {ν : V → ℤ}, (∀ x, x ≠ p → ν x = μ x) → (ps ++ [a]).map ν = (ps ++ [a]).map μ := by
    intro ν hν
    refine List.map_congr_left fun x hx => hν x ?_
    rintro rfl
    rcases List.mem_append.1 hx with hx | hx
    · exact hpps hx
    · exact hap (List.mem_singleton.1 hx).symm
  suffices H : (inner1 (pth (K := K) a ps) a p (hd a ps)).Deg μ (word ((p :: ps ++ [a]).map μ)).trace 0 by
    intro d hd k hk; exact e1.exact_iff.2 (H d hd k hk)
  rw [List.cons_append, List.map_cons, word_cons]
  rcases h with h | h
  · rw [h, trace_zero]
    have := (path_deg (K := K) (α := 0) (fun _ _ => rfl) (base0 a) ps haps hps μ).1
    refine this.shift0 fun κ hκ => ?_
    have := inner1_at (μ := μ) (κ := κ) (κ' := 0) fp hap hh (by omega) (by omega) (fun _ => by simpa using hκ)
      fun h' => (h' h).elim
    rwa [ite_eq_left h] at this
  · rw [h, trace_three]
    have := (path_deg (K := K) (α := Pi.single a 1) (fun x hx => by simp [hx]) (base3 a) ps haps hps
      (μ - Pi.single p 1 - Pi.single p 1 - Pi.single p 1)).2.1
    rw [red fun x hx => by simp [hx]] at this
    intro d hd
    have h3 := this d hd
    have := inner1_at (μ := μ) (κ := 0) (κ' := d - 3) fp hap hh (by omega) (by omega) (fun h' => by omega)
      fun _ => by
        rwa [show μ - Pi.single a 1 - Pi.single p 1 - Pi.single p 1 - Pi.single (Cx.hd a ps) 1 - Pi.single p 1 =
          μ - Pi.single p 1 - Pi.single p 1 - Pi.single p 1 - Pi.single a 1 - Pi.single (Cx.hd a ps) 1 by abel]
    rwa [ite_eq_right (by omega), show (d : ℤ) - 3 + 3 = d - 0 by ring] at this

end Cx
end Granular
