import Granular.Graph
import Granular.PathRules

/-!
# Cycles are granular

Over an arbitrary field. If every weight is `1` or `2`, the local rules of `PathRules` shorten the cycle until at most
one inner vertex is left. If some weight is not `1` or `2`, that vertex is deleted and a path remains.
-/

set_option linter.unusedSimpArgs false

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]
namespace Cx

@[simp] theorem pt_d (m : (pt : Cx K V).M) : (pt : Cx K V).d m = 0 := rfl

/-- The edges of the path `a, ps, b`. -/
def pathE (a : V) : List V → V → List (V × V)
  | [], b => [(a, b)]
  | p :: ps, b => (a, p) :: pathE p ps b

omit [DecidableEq V] in
theorem pathE_split (b : V) : ∀ ps : List V, ∃ c es, (∀ x, pathE x ps b = (x, c) :: es) ∧ (c = b ∨ c ∈ ps) ∧
    ∀ e ∈ es, (e.1 = b ∨ e.1 ∈ ps) ∧ (e.2 = b ∨ e.2 ∈ ps)
  | [] => ⟨b, [], fun _ => rfl, Or.inl rfl, by simp⟩
  | p :: ps => by
    obtain ⟨c, es, h1, h2, h3⟩ := pathE_split b ps
    refine ⟨p, pathE p ps b, fun _ => rfl, Or.inr (by simp), ?_⟩
    rw [h1 p]
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨Or.inr (by simp), h2.imp_right (by simp +contextual)⟩
    · exact ⟨(h3 e he).1.imp_right (by simp +contextual), (h3 e he).2.imp_right (by simp +contextual)⟩

theorem gr_append (C : Cx K V) (vs : List V) (a : V) (es : List (V × V)) :
    gr C (vs ++ [a]) es = gr (C.addVertex a) vs es := by
  simp [gr, List.foldr_append]

section
variable {X : Cx K V} {a b p q : V} {ps : List V} {es : List (V × V)}

theorem eqv_inner1 (hes : ∀ e ∈ es, e.1 ≠ p ∧ e.2 ≠ p) :
    Eqv (gr X (p :: ps) ((a, p) :: (p, b) :: es)) (inner1 (gr X ps es) a p b) :=
  ((gr_move hes).addEdge p b).addEdge a p

theorem eqv_inner2 (hp : ∀ e ∈ es, e.1 ≠ p ∧ e.2 ≠ p) (hq : ∀ e ∈ es, e.1 ≠ q ∧ e.2 ≠ q) :
    Eqv (gr X (p :: q :: ps) ((a, p) :: (p, q) :: (q, b) :: es)) (inner2 (gr X ps es) a p q b) :=
  ((((gr_move hp).trans ((gr_move hq).addVertex p)).addEdge q b).addEdge p q).addEdge a p

end

/-- The degree in which the homology of a cycle lives, for the total weight `N`. -/
def cdeg (N : ℤ) : ℤ := N - (N + 1) / 3

theorem cdeg_sub_three (N : ℤ) : cdeg (N - 3) = cdeg N - 2 := by unfold cdeg; omega

section
variable {a p : V} {μ : V → ℤ}

theorem loop_at (h : μ a = 1 ∨ μ a = 2) : (gr ((pt : Cx K V).addVertex a) [] [(a, a)]).At μ (cdeg (μ a)) := by
  intro k hk
  rintro ⟨⟨m0, m1⟩, n0, n1⟩ hz -
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hz
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  have key : m0 = 0 ∧ m1 = 0 ∧ n0 = 0 ∧ n1 = 0 := by
    unfold cdeg at hk
    refine ⟨pt_zero (fun e => ?_) h0, pt_zero (fun e => ?_) h1, pt_zero (fun e => ?_) h2, pt_zero (fun e => ?_) h3⟩ <;>
    · have e1 := congrFun e.1 a
      have e2 := e.2
      simp at e1
      rcases h with h | h <;> rw [h] at e1 hk <;> omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := key
  exact map_zero _

set_option hygiene false in
local macro "gone" h:ident : tactic => `(tactic| (
  refine pt_zero (fun e => ?_) $h
  have e1 := congrFun e.1 a
  have e2 := e.2
  have e3 := congrFun e.1 p
  simp [hap, hap.symm, h1, h2] at e1 e3
  try omega))

theorem digon_at (hap : a ≠ p) (h1 : μ a = 1 ∨ μ a = 2) (h2 : μ p = 1 ∨ μ p = 2) :
    (inner1 ((pt : Cx K V).addVertex a) a p a).At μ (cdeg (μ a + μ p)) := by
  intro k hk
  rintro ⟨⟨⟨⟨a0, a1⟩, a2, a3⟩, ⟨a4, a5⟩, a6, a7⟩, ⟨⟨b0, b1⟩, b2, b3⟩, ⟨b4, b5⟩, b6, b7⟩ hz dz
  obtain ⟨⟨⟨⟨ma0, ma1⟩, ma2, ma3⟩, ⟨ma4, ma5⟩, ma6, ma7⟩, ⟨⟨mb0, mb1⟩, mb2, mb3⟩, ⟨mb4, mb5⟩, mb6, mb7⟩ := hz
  unfold cdeg at hk
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hk
  · obtain rfl : a0 = 0 := by gone ma0
    obtain rfl : a1 = 0 := by gone ma1
    obtain rfl : a2 = 0 := by gone ma2
    obtain rfl : a4 = 0 := by gone ma4
    obtain rfl : a5 = 0 := by gone ma5
    obtain rfl : a6 = 0 := by gone ma6
    obtain rfl : a7 = 0 := by gone ma7
    obtain rfl : b0 = 0 := by gone mb0
    obtain rfl : b1 = 0 := by gone mb1
    obtain rfl : b2 = 0 := by gone mb2
    obtain rfl : b3 = 0 := by gone mb3
    obtain rfl : b4 = 0 := by gone mb4
    obtain rfl : b5 = 0 := by gone mb5
    obtain rfl : b6 = 0 := by gone mb6
    obtain rfl : b7 = 0 := by gone mb7
    simp [hap, hap.symm] at dz
    subst dz
    exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  · obtain rfl : a0 = 0 := by gone ma0
    obtain rfl : a1 = 0 := by gone ma1
    obtain rfl : a2 = 0 := by gone ma2
    obtain rfl : a3 = 0 := by gone ma3
    obtain rfl : a4 = 0 := by gone ma4
    obtain rfl : a5 = 0 := by gone ma5
    obtain rfl : a6 = 0 := by gone ma6
    obtain rfl : a7 = 0 := by gone ma7
    obtain rfl : b0 = 0 := by gone mb0
    obtain rfl : b1 = 0 := by gone mb1
    obtain rfl : b2 = 0 := by gone mb2
    obtain rfl : b3 = 0 := by gone mb3
    obtain rfl : b4 = 0 := by gone mb4
    obtain rfl : b5 = 0 := by gone mb5
    obtain rfl : b6 = 0 := by gone mb6
    obtain rfl : b7 = 0 := by gone mb7
    exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  · obtain rfl : a0 = 0 := by gone ma0
    obtain rfl : a1 = 0 := by gone ma1
    obtain rfl : a2 = 0 := by gone ma2
    obtain rfl : a3 = 0 := by gone ma3
    obtain rfl : a4 = 0 := by gone ma4
    obtain rfl : a5 = 0 := by gone ma5
    obtain rfl : a6 = 0 := by gone ma6
    obtain rfl : a7 = 0 := by gone ma7
    obtain rfl : b0 = 0 := by gone mb0
    obtain rfl : b1 = 0 := by gone mb1
    obtain rfl : b2 = 0 := by gone mb2
    obtain rfl : b3 = 0 := by gone mb3
    obtain rfl : b4 = 0 := by gone mb4
    obtain rfl : b5 = 0 := by gone mb5
    obtain rfl : b6 = 0 := by gone mb6
    obtain rfl : b7 = 0 := by gone mb7
    exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  · obtain rfl : a0 = 0 := by gone ma0
    obtain rfl : a1 = 0 := by gone ma1
    obtain rfl : a2 = 0 := by gone ma2
    obtain rfl : a3 = 0 := by gone ma3
    obtain rfl : a4 = 0 := by gone ma4
    obtain rfl : a5 = 0 := by gone ma5
    obtain rfl : a6 = 0 := by gone ma6
    obtain rfl : a7 = 0 := by gone ma7
    obtain rfl : b0 = 0 := by gone mb0
    obtain rfl : b1 = 0 := by gone mb1
    obtain rfl : b2 = 0 := by gone mb2
    obtain rfl : b3 = 0 := by gone mb3
    obtain rfl : b5 = 0 := by gone mb5
    obtain rfl : b6 = 0 := by gone mb6
    obtain rfl : b7 = 0 := by gone mb7
    refine ⟨(((((0, 0), (0, 0)), ((0, 0), (0, 0))), (((0, 0), (0, b4)), ((0, 0), (0, 0))))), ?_, ?_⟩
    · simp only [Submodule.mem_prod, Submodule.zero_mem, and_true, true_and]
      exact mem_congr mb4 (by abel) (by ring)
    · simp [hap, hap.symm, pt_d]

/-- The cycle through `a` with inner vertices `ps`, all weights `1` or `2`. -/
theorem arc_at (n : ℕ) : ∀ (ps : List V) (μ : V → ℤ), ps.length = n → (a :: ps).Nodup →
    (∀ x ∈ a :: ps, μ x = 1 ∨ μ x = 2) →
    (gr ((pt : Cx K V).addVertex a) ps (pathE a ps a)).At μ (cdeg ((a :: ps).map μ).sum) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ps μ hn hnd hμ
  match ps, hn, hnd, hμ with
  | [], _, _, hμ =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact loop_at (hμ a (by simp))
  | [p], _, hnd, hμ =>
    have hap : a ≠ p := by simp at hnd; exact hnd
    have := digon_at (K := K) hap (hμ a (by simp)) (hμ p (by simp))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact this
  | p :: q :: ps, hn, hnd, hμ =>
    obtain ⟨b, es, hE, hb, hes⟩ := pathE_split a ps
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hap, haq, haps⟩, ⟨hpq, hpps⟩, hqps, hps⟩ := hnd
    have hbp : b ≠ p := by rintro rfl; exact hb.elim (Ne.symm hap) hpps
    have hbq : b ≠ q := by rintro rfl; exact hb.elim (Ne.symm haq) hqps
    have ep : ∀ e ∈ es, e.1 ≠ p ∧ e.2 ≠ p := fun e he =>
      ⟨by rintro h; have := (hes e he).1; rw [h] at this; exact this.elim (Ne.symm hap) hpps,
       by rintro h; have := (hes e he).2; rw [h] at this; exact this.elim (Ne.symm hap) hpps⟩
    have eq : ∀ e ∈ es, e.1 ≠ q ∧ e.2 ≠ q := fun e he =>
      ⟨by rintro h; have := (hes e he).1; rw [h] at this; exact this.elim (Ne.symm haq) hqps,
       by rintro h; have := (hes e he).2; rw [h] at this; exact this.elim (Ne.symm haq) hqps⟩
    set X := (pt : Cx K V).addVertex a with hX
    have fp : (gr X ps es).Free p := gr_free ((free_pt p).addVertex (Ne.symm hap)) hpps ep
    have fq : (gr X ps es).Free q := gr_free ((free_pt q).addVertex (Ne.symm haq)) hqps eq
    have e2 : Eqv (gr X (p :: q :: ps) (pathE a (p :: q :: ps) a)) (inner2 (gr X ps es) a p q b) := by
      rw [pathE, pathE, hE q]; exact eqv_inner2 ep eq
    have e1 : Eqv (gr X (p :: ps) (pathE a (p :: ps) a)) (inner1 (gr X ps es) a p b) := by
      rw [pathE, hE p]; exact eqv_inner1 ep
    have e0 : gr X ps (pathE a ps a) = (gr X ps es).addEdge a b := by rw [hE a]; rfl
    have other : ∀ ν : V → ℤ, (∀ x, x ≠ p → x ≠ q → ν x = μ x) → ν a = μ a ∧ ps.map ν = ps.map μ ∧
        ∀ x ∈ ps, ν x = 1 ∨ ν x = 2 := fun ν hν =>
      ⟨hν a hap haq, List.map_congr_left fun x hx => hν x (fun h => hpps (h ▸ hx)) (fun h => hqps (h ▸ hx)),
       fun x hx => by
        rw [hν x (fun h => hpps (h ▸ hx)) (fun h => hqps (h ▸ hx))]; exact hμ x (by simp [hx])⟩
    have ha := hμ a (by simp)
    have IH1 : ∀ ν : V → ℤ, (∀ x, x ≠ p → x ≠ q → ν x = μ x) → (ν p = 1 ∨ ν p = 2) →
        (inner1 (gr X ps es) a p b).At ν (cdeg (μ a + (ν p + (ps.map μ).sum))) := by
      intro ν hν hp
      obtain ⟨h1, h2, h3⟩ := other ν hν
      have := ih (ps.length + 1) (by simp at hn; omega) (p :: ps) ν rfl (by simp [hap, haps, hpps, hps]) (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [h1]; exact ha
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hp
        · exact h3 x hx)
      simp only [List.map_cons, List.sum_cons, h1, h2] at this
      intro k hk; exact e1.exact_iff.1 (this k hk)
    have IH0 : ∀ ν : V → ℤ, (∀ x, x ≠ p → x ≠ q → ν x = μ x) →
        ((gr X ps es).addEdge a b).At ν (cdeg (μ a + (ps.map μ).sum)) := by
      intro ν hν
      obtain ⟨h1, h2, h3⟩ := other ν hν
      have := ih ps.length (by simp at hn; omega) ps ν rfl (by simp [haps, hps]) (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [h1]; exact ha
        · exact h3 x hx)
      simp only [List.map_cons, List.sum_cons, h1, h2] at this
      rwa [e0] at this
    intro k hk
    rw [e2.exact_iff]
    simp only [List.map_cons, List.sum_cons] at hk
    set S := (ps.map μ).sum with hS
    rcases hμ p (by simp) with h1 | h1 <;> rcases hμ q (by simp) with h2 | h2 <;> rw [h1, h2] at hk
    · refine rule11 fp fq hpq hap haq hbp hbq h1 h2 (IH1 _ ?_ ?_ k ?_)
      · intro x hx hx'; simp [hx, hx']
      · right; simp [hpq, h1]
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpq, h1]
        rwa [show μ a + (1 + 1 - 0 + S) = μ a + (1 + (1 + S)) by ring]
    · refine rule12 fp fq hpq hap haq hbp hbq h1 h2 (IH0 _ ?_ _ ?_)
      · intro x hx hx'; simp [hx, hx']
      · have := cdeg_sub_three (μ a + (1 + (2 + S)))
        rw [show μ a + (1 + (2 + S)) - 3 = μ a + S by ring] at this
        omega
    · refine rule21 fp fq hpq hap haq hbp hbq h1 h2 (IH0 _ ?_ _ ?_)
      · intro x hx hx'; simp [hx, hx']
      · have := cdeg_sub_three (μ a + (2 + (1 + S)))
        rw [show μ a + (2 + (1 + S)) - 3 = μ a + S by ring] at this
        omega
    · refine rule22 fp fq hpq hap haq hbp hbq h1 h2 (IH1 _ ?_ ?_ _ ?_)
      · intro x hx hx'; simp [hx, hx']
      · left; simp [hpq, h1]
      · have := cdeg_sub_three (μ a + (2 + (2 + S)))
        simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpq, h1]
        rw [show μ a + (2 + (2 + S)) - 3 = μ a + (2 - 1 - 0 - 0 + S) by ring] at this
        omega

/-- A vertex of degree two whose weight is not `1` or `2` can be deleted. -/
theorem inner1_at {R : Cx K V} {b : V} {κ κ' : ℤ} (hp : R.Free p) (hap : a ≠ p) (hbp : b ≠ p) (h1 : μ p ≠ 1) (h2 : μ p ≠ 2)
    (h : μ p = 0 → R.At μ κ)
    (h' : μ p ≠ 0 → R.At (μ - Pi.single a 1 - Pi.single p 1 - Pi.single p 1 - Pi.single b 1 - Pi.single p 1) κ') :
    (inner1 R a p b).At μ (if μ p = 0 then κ else κ' + 3) := by
  intro k hk
  rintro ⟨⟨⟨a0, a1⟩, a2, a3⟩, ⟨b0, b1⟩, b2, b3⟩ hz dz
  obtain ⟨⟨⟨ma0, ma1⟩, ma2, ma3⟩, ⟨mb0, mb1⟩, mb2, mb3⟩ := hz
  have z0 : ∀ {j : ℤ} {ν : V → ℤ} {l : ℤ} {m : R.M}, m ∈ R.W ν l → ν p = μ p - j → μ p ≠ j → m = 0 :=
    fun hm e hj => hp.W0 hm (by rw [e]; omega)
  obtain rfl := z0 (j := 1) ma1 (by simp) h1
  obtain rfl := z0 (j := 1) ma2 (by simp [hbp.symm]) h1
  obtain rfl := z0 (j := 2) ma3 (by simp [hbp.symm]; ring) h2
  obtain rfl := z0 (j := 1) mb0 (by simp [hap.symm]) h1
  obtain rfl := z0 (j := 2) mb1 (by simp [hap.symm]; ring) h2
  obtain rfl := z0 (j := 2) mb2 (by simp [hap.symm, hbp.symm]; ring) h2
  by_cases h0 : μ p = 0
  · obtain rfl := z0 (j := 3) mb3 (by simp [hap.symm, hbp.symm]; ring) (by omega)
    rw [ite_eq_left h0] at hk
    simp [hap, hbp, hp.ann0] at dz
    obtain ⟨y, hy, dy⟩ := h h0 k hk a0 ma0 dz
    refine ⟨(((y, 0), (0, 0)), ((0, 0), (0, 0))), ?_, by simp [dy, hap, hbp, hp.ann0]⟩
    simp only [Submodule.mem_prod, Submodule.zero_mem, and_true]
    exact hy
  · obtain rfl := z0 (j := 0) ma0 (by simp) h0
    rw [ite_eq_right h0] at hk
    simp [hap, hbp, hp.ann0] at dz
    obtain ⟨y, hy, dy⟩ := h' h0 (k - 3) (by omega) b3 (mem_congr mb3 rfl (by ring)) dz
    refine ⟨(((0, 0), (0, 0)), ((0, 0), (0, -y))), ?_, by simp [dy, hap, hbp, hp.ann0]⟩
    simp only [Submodule.mem_prod, Submodule.zero_mem, and_true, true_and]
    exact Submodule.neg_mem _ (mem_congr hy rfl (by ring))

theorem inner1_conc {R : Cx K V} {b : V} (hp : R.Free p) (hap : a ≠ p) (hbp : b ≠ p) (H : R.Gran) (h1 : μ p ≠ 1)
    (h2 : μ p ≠ 2) : (inner1 R a p b).Conc μ :=
  let ⟨_, h⟩ := H μ
  let ⟨_, h'⟩ := H (μ - Pi.single a 1 - Pi.single p 1 - Pi.single p 1 - Pi.single b 1 - Pi.single p 1)
  ⟨_, inner1_at hp hap hbp h1 h2 (fun _ => h) fun _ => h'⟩

/-- Paths are granular. -/
theorem path_gran (n : ℕ) : ∀ (b : V) (ps : List V), ps.length = n → a ≠ b → a ∉ ps → (b :: ps).Nodup →
    (gr (pt : Cx K V) (b :: a :: ps) (pathE b ps a)).Gran := by
  have hK : ∀ m : ℕ, 0 < m → m ≤ 1 → (m : K) ≠ 0 := fun m h1 h2 => by
    obtain rfl : m = 1 := by omega
    simp
  have g0 : ((pt : Cx K V).addVertex a).Gran :=
    gran_star (a := 0) (fun m h1 h2 => hK m h1 (by omega)) (free_pt a) gran_pt
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b ps hn hab ha hnd
  match ps, hn, ha, hnd with
  | [], _, _, _ =>
    exact gran_leaf (X := (pt : Cx K V).addVertex a) ((free_pt b).addVertex hab.symm) hab g0
      (gran_star (a := 1) hK (free_pt a) gran_pt)
  | r :: rs, hn, ha, hnd =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ha
    obtain ⟨⟨hbr, hbs⟩, hrs, hnd⟩ := hnd
    have hmem : ∀ (x : V) (qs : List V), ∀ e ∈ pathE x qs a, (e.1 = x ∨ e.1 = a ∨ e.1 ∈ qs) ∧
        (e.2 = x ∨ e.2 = a ∨ e.2 ∈ qs) := by
      intro x qs e he
      obtain ⟨c, es, h1, h2, h3⟩ := pathE_split a qs
      rw [h1 x] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨Or.inl rfl, Or.inr h2⟩
      · exact ⟨Or.inr (h3 e he).1, Or.inr (h3 e he).2⟩
    have step : ∀ (x y : V) (qs : List V), x ≠ a → x ≠ y → x ∉ qs → a ≠ y → a ∉ qs → y ∉ qs → qs.Nodup →
        Eqv (gr (pt : Cx K V) (x :: a :: y :: qs) (pathE x (y :: qs) a))
          ((gr (pt : Cx K V) (y :: a :: qs) (pathE y qs a)).hang x y) ∧
        (gr (pt : Cx K V) (y :: a :: qs) (pathE y qs a)).Free x := by
      intro x y qs hxa hxy hxq hay haq hyq hqs
      have hx : ∀ e ∈ pathE y qs a, e.1 ≠ x ∧ e.2 ≠ x := by
        intro e he
        have := hmem y qs e he
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [h] at this; tauto
        · rw [h] at this; tauto
      refine ⟨((gr_move hx).trans ((gr_perm_vertices (List.Perm.swap _ _ _) ?_ _).addVertex x)).addEdge x y, ?_⟩
      · simp [hay, haq, hyq, hqs]
      · exact gr_free (free_pt x) (by simp [hxa, hxy, hxq]) hx
    obtain ⟨e1, f1⟩ := step b r rs hab.symm hbr hbs ha.1 ha.2 hrs hnd
    rw [e1.gran_iff]
    refine gran_leaf f1 (Ne.symm hbr) (ih rs.length (by simp at hn; omega) r rs rfl ha.1 ha.2 (by simp [hrs, hnd])) ?_
    match rs, hn, ha, hbs, hrs, hnd with
    | [], _, ha, _, _, _ =>
      exact gran_leg (X := (pt : Cx K V).addVertex a) ((free_pt r).addVertex (Ne.symm ha.1)) ha.1 g0
    | s :: ss, hn, ha, hbs, hrs, hnd =>
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ha hrs hbs
      obtain ⟨e2, f2⟩ := step r s ss (Ne.symm ha.1) hrs.1 hrs.2 ha.2.1 ha.2.2 hnd.1 hnd.2
      rw [(e2.cone r).gran_iff]
      exact gran_leg f2 (Ne.symm hrs.1) (ih ss.length (by simp at hn; omega) s ss rfl ha.2.1 ha.2.2 (by simp [hnd]))

/-- A cycle with a vertex of weight different from `1` and `2`. -/
theorem arc_conc {ps : List V} (hnd : (a :: p :: ps).Nodup) (h1 : μ p ≠ 1) (h2 : μ p ≠ 2) :
    (gr ((pt : Cx K V).addVertex a) (p :: ps) (pathE a (p :: ps) a)).Conc μ := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hap, haps⟩, hpps, hps⟩ := hnd
  obtain ⟨b, es, hE, hb, hes⟩ := pathE_split a ps
  have hbp : b ≠ p := by rintro rfl; exact hb.elim (Ne.symm hap) hpps
  have ep : ∀ e ∈ es, e.1 ≠ p ∧ e.2 ≠ p := fun e he =>
    ⟨by rintro h; have := (hes e he).1; rw [h] at this; exact this.elim (Ne.symm hap) hpps,
     by rintro h; have := (hes e he).2; rw [h] at this; exact this.elim (Ne.symm hap) hpps⟩
  have e1 : Eqv (gr ((pt : Cx K V).addVertex a) (p :: ps) (pathE a (p :: ps) a))
      (inner1 (gr ((pt : Cx K V).addVertex a) ps es) a p b) := by
    rw [pathE, hE p]; exact eqv_inner1 ep
  rw [e1.conc_iff]
  refine inner1_conc (gr_free ((free_pt p).addVertex (Ne.symm hap)) hpps ep) hap hbp ?_ h1 h2
  match ps, haps, hps, hE with
  | [], _, _, hE =>
    have : es = [] := by have := hE a; simp [pathE] at this; exact this.2
    subst this
    exact gran_star (a := 0) (fun m h1 h2 => by omega) (free_pt a) gran_pt
  | q :: qs, haps, hps, hE =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at haps hps
    have := path_gran (K := K) (a := a) _ q qs rfl haps.1 haps.2 (by simp [hps])
    have he : es = pathE q qs a := by have := hE a; simp [pathE] at this; exact this.2.symm
    subst he
    rw [← gr_append]
    refine (gr_perm_vertices ?_ (by simp [hps, haps.1, haps.2, Ne.symm haps.1]) _).gran_iff.1 this
    exact (List.Perm.cons _ (List.perm_append_singleton a qs).symm)

end
end Cx
end Granular
