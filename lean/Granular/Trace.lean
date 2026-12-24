import Granular.Lucas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.FinCases

/-!
# The Euler characteristic of a cycle as a trace

Laurent polynomials in the variables `z_p`, `p ∈ V`, are elements of `AddMonoidAlgebra ℤ (V → ℤ)`.
-/

namespace Granular
universe v
variable {V : Type v} [DecidableEq V]

/-- Laurent polynomials with integer coefficients in variables indexed by `V`. -/
abbrev Poly (V : Type v) := AddMonoidAlgebra ℤ (V → ℤ)

namespace Poly
open AddMonoidAlgebra

/-- The variable `z_p`. -/
noncomputable def z (p : V) : Poly V := single (Pi.single p 1) 1

/-- The sum of the absolute values of the coefficients. -/
noncomputable def l1 (x : Poly V) : ℤ := ∑ᶠ μ, |x.coeff μ|

/-- The variable `z_p` does not occur. -/
def Avoid (p : V) (x : Poly V) : Prop := ∀ μ, x.coeff μ ≠ 0 → μ p = 0

theorem z_pow (p : V) (m : ℕ) : z p ^ m = single (Pi.single p (m : ℤ)) 1 := by
  rw [z, single_pow, one_pow, ← Pi.single_smul]; simp

theorem coeff_z_pow_mul (p : V) (m : ℕ) (x : Poly V) (μ : V → ℤ) :
    (z p ^ m * x).coeff μ = x.coeff (μ - Pi.single p (m : ℤ)) := by
  rw [z_pow, coeff_single_mul_apply, one_mul, neg_add_eq_sub]

/-- The polynomial `Y₀ + z Y₁ + z² Y₂ + z³ Y₃`. -/
noncomputable def four (p : V) (Y : Fin 4 → Poly V) : Poly V := ∑ m : Fin 4, z p ^ (m : ℕ) * Y m

theorem coeff_four {p : V} {Y : Fin 4 → Poly V} (hY : ∀ m, Avoid p (Y m)) (μ : V → ℤ) (m : Fin 4) (h : μ p = (m : ℕ)) :
    (four p Y).coeff μ = (Y m).coeff (μ - Pi.single p (μ p)) := by
  rw [four, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single m]
  · rw [coeff_z_pow_mul, h]
  · intro i _ hi
    rw [coeff_z_pow_mul]
    by_contra hne
    have := hY i _ hne
    simp only [Pi.sub_apply, Pi.single_eq_same, h] at this
    exact hi (Fin.ext (by omega))
  · simp

theorem coeff_four_zero {p : V} {Y : Fin 4 → Poly V} (hY : ∀ m, Avoid p (Y m)) (μ : V → ℤ)
    (h : ∀ m : Fin 4, μ p ≠ (m : ℕ)) : (four p Y).coeff μ = 0 := by
  rw [four, coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_z_pow_mul]
  by_contra hne
  have := hY i _ hne
  simp only [Pi.sub_apply, Pi.single_eq_same] at this
  exact h i (by omega)

theorem abs_coeff_four {p : V} {Y : Fin 4 → Poly V} (hY : ∀ m, Avoid p (Y m)) (μ : V → ℤ) :
    |(four p Y).coeff μ| = ∑ m : Fin 4, |(Y m).coeff (μ - Pi.single p ((m : ℕ) : ℤ))| := by
  have key : ∀ i : Fin 4, μ p ≠ (i : ℕ) → (Y i).coeff (μ - Pi.single p ((i : ℕ) : ℤ)) = 0 := by
    intro i hi
    by_contra hne
    have := hY i _ hne
    simp only [Pi.sub_apply, Pi.single_eq_same] at this
    exact hi (by omega)
  by_cases h : ∃ m : Fin 4, μ p = (m : ℕ)
  · obtain ⟨m, h⟩ := h
    rw [coeff_four hY μ m h, Finset.sum_eq_single m, h]
    · intro i _ hi
      rw [key i fun h' => hi (Fin.ext (by omega)), abs_zero]
    · simp
  · push Not at h
    rw [coeff_four_zero hY μ h, abs_zero]
    exact (Finset.sum_eq_zero fun i _ => by rw [key i (h i), abs_zero]).symm

theorem l1_four {p : V} {Y : Fin 4 → Poly V} (hY : ∀ m, Avoid p (Y m)) : l1 (four p Y) = ∑ m, l1 (Y m) := by
  have hf : ∀ m : Fin 4, (Function.support fun μ : V → ℤ => |(Y m).coeff (μ - Pi.single p ((m : ℕ) : ℤ))|).Finite := by
    intro m
    refine ((Y m).coeff.hasFiniteSupport.image (· + Pi.single p ((m : ℕ) : ℤ))).subset fun μ hμ => ?_
    exact ⟨μ - Pi.single p ((m : ℕ) : ℤ), by simpa using hμ, sub_add_cancel _ _⟩
  simp only [l1, abs_coeff_four hY]
  rw [finsum_sum_comm _ _ fun m _ => hf m]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact finsum_comp_equiv (Equiv.subRight (Pi.single p ((m : ℕ) : ℤ))) (f := fun μ => |(Y m).coeff μ|)

theorem avoid_four {p q : V} (hq : q ≠ p) {Y : Fin 4 → Poly V} (hY : ∀ m, Avoid q (Y m)) : Avoid q (four p Y) := by
  intro μ hμ
  rw [four, coeff_sum, Finsupp.finsetSum_apply] at hμ
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [coeff_z_pow_mul] at hm
  have := hY m _ hm
  simpa [hq] using this

/-! ### Products of transfer matrices -/

/-- The trace of `(a b; c d)` times the product of the transfer matrices of the vertices in the list. -/
noncomputable def trc : List V → ℤ → ℤ → ℤ → ℤ → Poly V
  | [], a, _, _, d => ((a + d : ℤ) : Poly V)
  | p :: ps, a, b, c, d =>
    four p ![trc ps a 0 c 0, trc ps (-a + b) (-a) (-c + d) (-c), trc ps (-b) (a - b) (-d) (c - d), trc ps 0 b 0 d]

omit [DecidableEq V] in
open Classical in
theorem coeff_int (m : ℤ) (μ : V → ℤ) : ((m : ℤ) : Poly V).coeff μ = if μ = 0 then m else 0 := by
  rw [show ((m : ℤ) : Poly V) = single 0 m from (intCast_def m).trans (by simp), coeff_single, Finsupp.single_apply]
  simp [eq_comm]

theorem avoid_trc {q : V} : ∀ {ps : List V}, q ∉ ps → ∀ a b c d, Avoid q (trc ps a b c d)
  | [], _, a, b, c, d => by
    intro μ hμ
    rw [trc, coeff_int] at hμ
    by_cases h : μ = 0
    · rw [h]; rfl
    · simp [h] at hμ
  | p :: ps, h, a, b, c, d => by
    rw [List.mem_cons, not_or] at h
    refine avoid_four h.1 fun m => ?_
    fin_cases m <;> exact avoid_trc h.2 _ _ _ _

theorem l1_trc : ∀ {ps : List V}, ps.Nodup → ∀ a b c d, l1 (trc ps a b c d) = cnt ps.length a b c d
  | [], _, a, b, c, d => by
    rw [trc, l1, finsum_eq_single _ (0 : V → ℤ)]
    · rw [coeff_int]; simp [cnt]
    · intro μ hμ; rw [coeff_int]; simp [hμ]
  | p :: ps, h, a, b, c, d => by
    rw [List.nodup_cons] at h
    rw [trc, l1_four, Fin.sum_univ_four, List.length_cons, cnt]
    · simp only [Matrix.cons_val]
      rw [l1_trc h.2, l1_trc h.2, l1_trc h.2, l1_trc h.2]
    · intro m; fin_cases m <;> exact avoid_trc h.1 _ _ _ _

theorem trc_cons (p : V) (ps : List V) (a b c d : ℤ) : trc (p :: ps) a b c d = trc ps a 0 c 0 +
    z p * trc ps (-a + b) (-a) (-c + d) (-c) + z p ^ 2 * trc ps (-b) (a - b) (-d) (c - d) + z p ^ 3 * trc ps 0 b 0 d := by
  rw [trc, four, Fin.sum_univ_four]; simp

theorem trc_lin : ∀ (ps : List V) (a b c d : ℤ), trc ps a b c d =
    a * trc ps 1 0 0 0 + b * trc ps 0 1 0 0 + c * trc ps 0 0 1 0 + d * trc ps 0 0 0 1
  | [], a, b, c, d => by simp [trc]
  | p :: ps, a, b, c, d => by
    simp only [trc_cons]
    rw [trc_lin ps a 0 c 0, trc_lin ps (-a + b) (-a) (-c + d) (-c), trc_lin ps (-b) (a - b) (-d) (c - d),
      trc_lin ps 0 b 0 d]
    simp only [neg_zero, zero_add, add_zero, sub_zero, zero_sub]
    rw [trc_lin ps (-1) (-1) 0 0, trc_lin ps 0 0 (-1) (-1)]
    rw [trc_lin ps 0 0 0 0]
    push_cast; ring

/-- The factor `1 - z_p` of a vertex. -/
noncomputable def fv (p : V) : Poly V := 1 - z p
/-- The factor `1 - z_p z_q` of an edge. -/
noncomputable def fe (e : V × V) : Poly V := 1 - z e.1 * z e.2

theorem path_poly (y : V) : ∀ (ps : List V) (x : V), (ps.map fv).prod * ((Cx.pathE x ps y).map fe).prod =
    trc ps 1 0 0 0 + z y * trc ps 0 0 1 0 - z x * trc ps 0 1 0 0 - z x * z y * trc ps 0 0 0 1
  | [], x => by simp [Cx.pathE, fe, trc]
  | p :: ps, x => by
    have h := path_poly y ps p
    simp only [Cx.pathE, List.map_cons, List.prod_cons]
    rw [show fv p * (ps.map fv).prod * (fe (x, p) * ((Cx.pathE p ps y).map fe).prod) =
      fv p * fe (x, p) * ((ps.map fv).prod * ((Cx.pathE p ps y).map fe).prod) by ring, h]
    simp only [trc_cons, neg_zero, zero_add, add_zero, sub_zero, zero_sub]
    rw [trc_lin ps (-1) (-1) 0 0, trc_lin ps 0 0 (-1) (-1), trc_lin ps 0 0 0 0, fv, fe]
    push_cast; ring

/-- The Euler characteristic of a cycle is a trace. -/
theorem cycle_poly (x : V) (ps : List V) : fv x * ((ps.map fv).prod * ((Cx.pathE x ps x).map fe).prod) =
    trc (x :: ps) 1 0 0 1 := by
  rw [path_poly, trc_cons]
  simp only [neg_zero, zero_add, add_zero, sub_zero, zero_sub]
  rw [trc_lin ps (-1) (-1) 1 0, trc_lin ps 0 1 (-1) (-1), fv]
  push_cast; ring

theorem coeff_fv_mul (p : V) (x : Poly V) (μ : V → ℤ) : (fv p * x).coeff μ = x.coeff μ - x.coeff (μ - Pi.single p 1) := by
  rw [fv, sub_mul, one_mul, coeff_sub, Finsupp.sub_apply, z, coeff_single_mul_apply, one_mul, neg_add_eq_sub]

theorem coeff_fe_mul (e : V × V) (x : Poly V) (μ : V → ℤ) :
    (fe e * x).coeff μ = x.coeff μ - x.coeff (μ - (Pi.single e.1 1 + Pi.single e.2 1)) := by
  rw [fe, sub_mul, one_mul, coeff_sub, Finsupp.sub_apply, z, z, single_mul_single, one_mul, coeff_single_mul_apply, one_mul,
    neg_add_eq_sub]

/-! ### Single coefficients -/

/-- The trace of `(a b; c d)` times the `n`-th power of the matrix `(-1 -1; 1 0)`, which has order three. -/
def tr3 : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ
  | 0, a, _, _, d => a + d
  | n + 1, a, b, c, d => tr3 n (-a + b) (-a) (-c + d) (-c)

theorem tr3_period (n : ℕ) (a b c d : ℤ) : tr3 (n + 3) a b c d = tr3 n a b c d := by
  simp only [tr3]; congr 1 <;> ring

theorem tr3_one (n : ℕ) : |tr3 n 1 0 0 1| = if 3 ∣ n then 2 else 1 := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  match n with
  | 0 => simp [tr3]
  | 1 => simp [tr3]
  | 2 => simp [tr3]
  | n + 3 => rw [tr3_period, ih n (by omega)]; simp

theorem coeff_trc : ∀ {ps : List V}, ps.Nodup → ∀ {μ : V → ℤ}, (∀ q ∈ ps, μ q = 1 ∨ μ q = 2) → (∀ q ∉ ps, μ q = 0) →
    ∀ a b c d, (trc ps a b c d).coeff μ = tr3 (ps.map fun q => (μ q).toNat).sum a b c d
  | [], _, μ, _, h0, a, b, c, d => by
    rw [trc, coeff_int]; simp [tr3, show μ = 0 from funext fun q => h0 q (by simp)]
  | p :: ps, hn, μ, h, h0, a, b, c, d => by
    rw [List.nodup_cons] at hn
    have hY : ∀ m, Avoid p (![trc ps a 0 c 0, trc ps (-a + b) (-a) (-c + d) (-c), trc ps (-b) (a - b) (-d) (c - d),
        trc ps 0 b 0 d] m) := by
      intro m; fin_cases m <;> exact avoid_trc hn.1 _ _ _ _
    have ne : ∀ q ∈ ps, q ≠ p := fun q hq e => hn.1 (e ▸ hq)
    have e1 : ∀ q ∈ ps, (μ - Pi.single p (μ p) : V → ℤ) q = μ q := fun q hq => by simp [ne q hq]
    have ih := coeff_trc hn.2 (μ := μ - Pi.single p (μ p)) (fun q hq => by rw [e1 q hq]; exact h q (by simp [hq]))
      (fun q hq => by
        by_cases hqp : q = p
        · subst hqp; simp
        · simpa [hqp] using h0 q (by simp [hqp, hq]))
    rw [List.map_congr_left (g := fun q => (μ q).toNat) fun q hq => by rw [e1 q hq]] at ih
    rw [trc, List.map_cons, List.sum_cons, add_comm (μ p).toNat]
    rcases h p (by simp) with hp | hp
    · rw [coeff_four hY μ 1 (by simp [hp])]
      simp only [Matrix.cons_val]
      rw [ih, hp]; rfl
    · rw [coeff_four hY μ 2 (by simp [hp])]
      simp only [Matrix.cons_val]
      rw [ih, hp, show Int.toNat 2 = 1 + 1 from rfl, ← add_assoc, tr3, tr3]
      congr 1 <;> ring

end Poly
end Granular
