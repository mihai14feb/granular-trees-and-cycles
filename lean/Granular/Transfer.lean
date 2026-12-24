import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The transfer matrices

`letter w` is a `3 × 3` matrix of monomials for every weight `w ∈ {0, 1, 2, 3}` of a vertex. The product along the vertices of
a path or a cycle describes the degree of the homology in this weight. Here we only add up these products over all weights.
-/

namespace Granular
open Polynomial Matrix

/-- The transfer matrix of a vertex of weight `w`. -/
noncomputable def letter (w : ℤ) : Matrix (Fin 3) (Fin 3) ℤ[X] :=
  if w = 0 then !![1, 0, 0; 0, 0, 0; 1, 0, 0]
  else if w = 1 then !![0, 0, X; 1, 0, 0; 0, X, 0]
  else if w = 2 then !![0, X ^ 2, 0; 0, 0, X; X, 0, 0]
  else if w = 3 then !![0, 0, 0; 0, X ^ 2, 0; 0, X ^ 2, 0]
  else 0

theorem letter_zero : letter 0 = !![1, 0, 0; 0, 0, 0; 1, 0, 0] := by simp [letter]
theorem letter_one : letter 1 = !![0, 0, X; 1, 0, 0; 0, X, 0] := by simp [letter]
theorem letter_two : letter 2 = !![0, X ^ 2, 0; 0, 0, X; X, 0, 0] := by simp [letter]
theorem letter_three : letter 3 = !![0, 0, 0; 0, X ^ 2, 0; 0, X ^ 2, 0] := by simp [letter]
theorem letter_out {w : ℤ} (h0 : w ≠ 0) (h1 : w ≠ 1) (h2 : w ≠ 2) (h3 : w ≠ 3) : letter w = 0 := by
  simp [letter, h0, h1, h2, h3]

/-- The product of the transfer matrices of a list of weights. -/
noncomputable def word (ws : List ℤ) : Matrix (Fin 3) (Fin 3) ℤ[X] := (ws.map letter).prod

@[simp] theorem word_nil : word [] = 1 := by simp [word]
@[simp] theorem word_cons (w : ℤ) (ws : List ℤ) : word (w :: ws) = letter w * word ws := by simp [word]
theorem word_append (ws ws' : List ℤ) : word (ws ++ ws') = word ws * word ws' := by simp [word]

/-- The correction for weights with entries `1` and `2` and sum `N`. -/
noncomputable def corr (N : ℕ) : ℤ[X] := if 3 ∣ N then -X ^ (N - (N + 1) / 3) else X ^ (N - (N + 1) / 3)

/-- The polynomials `S₀ = 2`, `S₁ = 1 + z²`, `Sₙ₊₂ = (1 + z²) Sₙ₊₁ + z (1 + z)² Sₙ`. At `z = 1` they are `2ⁿ Lₙ` with the
Lucas numbers `Lₙ`. -/
noncomputable def lucasPoly : ℕ → ℤ[X]
  | 0 => 2
  | 1 => 1 + X ^ 2
  | n + 2 => (1 + X ^ 2) * lucasPoly (n + 1) + X * (1 + X) ^ 2 * lucasPoly n

/-- The Poincaré polynomial of the cycle with `n ≥ 3` vertices. -/
noncomputable def poincare (n : ℕ) : ℤ[X] := lucasPoly n + ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ[X]) * corr (n + k)

/-- The sum of the transfer matrices. -/
noncomputable def total : Matrix (Fin 3) (Fin 3) ℤ[X] := !![1, X ^ 2, X; 1, X ^ 2, X; 1 + X, X + X ^ 2, 0]

theorem total_sq : total ^ 2 = !![1 + 2 * X ^ 2 + X, X ^ 2 + X ^ 4 + X ^ 2 + X ^ 3, X + X ^ 3; 1 + 2 * X ^ 2 + X, X ^ 2 + X ^ 4 + X ^ 2 + X ^ 3, X + X ^ 3;
    1 + X + X + X ^ 2, X ^ 2 + X ^ 3 + X ^ 3 + X ^ 4, X + X ^ 2 + X ^ 2 + X ^ 3] := by
  rw [pow_two, total, Matrix.mul_fin_three]
  congr 1
  funext i
  fin_cases i <;> funext j <;> fin_cases j <;>
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring

theorem total_cube : total ^ 3 = (1 + X ^ 2 : ℤ[X]) • total ^ 2 + (X * (1 + X) ^ 2 : ℤ[X]) • total := by
  rw [pow_succ, total_sq, total, Matrix.mul_fin_three]
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem trace_total : ∀ n : ℕ, (total ^ (n + 1)).trace = lucasPoly (n + 1)
  | 0 => by simp [total, lucasPoly, Matrix.trace_fin_three]
  | 1 => by
    rw [total_sq, Matrix.trace_fin_three]
    simp [lucasPoly]; ring
  | n + 2 => by
    rw [lucasPoly, ← trace_total n, ← trace_total (n + 1), show n + 2 + 1 = n + 3 by ring, pow_add, total_cube, mul_add,
      mul_smul_comm, mul_smul_comm, trace_add, trace_smul, trace_smul, ← pow_add, ← pow_succ]
    simp

theorem sum_letter : ∑ w : Fin 4, letter ((w : ℕ) : ℤ) = total := by
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  rw [letter_zero, letter_one, letter_two, letter_three, total]
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp

/-- Sum over all functions on `Fin (n + 1)`. -/
theorem sum_fun_succ {A : Type*} [AddCommMonoid A] {n q : ℕ} (F : (Fin (n + 1) → Fin q) → A) :
    ∑ f, F f = ∑ w, ∑ f : Fin n → Fin q, F (Fin.cons w f) := by
  rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ => Fin q).sum_comp]
  rfl

theorem sum_word : ∀ n : ℕ, ∑ f : Fin n → Fin 4, word (List.ofFn fun i => ((f i : ℕ) : ℤ)) = total ^ n
  | 0 => by simp
  | n + 1 => by
    rw [sum_fun_succ]
    simp only [List.ofFn_succ, word_cons, Fin.cons_zero, Fin.cons_succ]
    simp only [← Finset.mul_sum]
    rw [sum_word n, ← Finset.sum_mul, sum_letter, pow_succ']

theorem sum_basic : ∀ (n : ℕ) (h : ℕ → ℤ[X]),
    ∑ f : Fin n → Fin 4, (if ∀ i, f i = 1 ∨ f i = 2 then h (∑ i, (f i : ℕ)) else 0) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ[X]) * h (n + k)
  | 0, h => by simp
  | n + 1, h => by
    have key := Finset.sum_choose_succ_mul (R := ℤ[X]) (fun i _ => h (n + 1 + i)) n
    rw [key, sum_fun_succ, Fin.sum_univ_four]
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ]
    have e1 := sum_basic n fun N => h (1 + N)
    have e2 := sum_basic n fun N => h (2 + N)
    simp only [show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, or_self, false_and, ite_false, Finset.sum_const_zero, zero_add, add_zero, true_or, or_true,
      true_and, Fin.val_one, Fin.val_two]
    rw [e1, e2]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> congr 2 <;> ring

/-! ### Weights with entries `1` and `2` -/

theorem letter_one_sq : letter 1 * letter 1 = letter 2 := by
  rw [letter_one, letter_two, Matrix.mul_fin_three]
  congr 1
  funext i
  fin_cases i <;> funext j <;> fin_cases j <;>
    simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring

theorem letter_one_cube : letter 1 ^ 3 = (X ^ 2 : ℤ[X]) • (1 : Matrix (Fin 3) (Fin 3) ℤ[X]) := by
  rw [pow_succ, pow_two, letter_one_sq, letter_two, letter_one, Matrix.mul_fin_three]
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [pow_two]

theorem word_basic : ∀ ws : List ℤ, (∀ w ∈ ws, w = 1 ∨ w = 2) → word ws = letter 1 ^ (ws.map Int.toNat).sum
  | [], _ => by simp
  | w :: ws, h => by
    rw [word_cons, word_basic ws fun x hx => h x (by simp [hx]), List.map_cons, List.sum_cons, pow_add]
    rcases h w (by simp) with rfl | rfl
    · simp
    · rw [← letter_one_sq, ← pow_two]; rfl

theorem trace_basic (N : ℕ) : (letter 1 ^ N).trace = if 3 ∣ N then 3 * X ^ (N - (N + 1) / 3) else 0 := by
  induction N using Nat.strong_induction_on with | _ N ih =>
  match N with
  | 0 => simp
  | 1 => simp [letter_one, Matrix.trace_fin_three]
  | 2 => simp [pow_two, letter_one_sq, letter_two, Matrix.trace_fin_three]
  | N + 3 =>
    rw [pow_add, letter_one_cube, mul_smul_comm, mul_one, trace_smul, ih N (by omega), smul_eq_mul,
      show N + 3 - (N + 3 + 1) / 3 = N - (N + 1) / 3 + 2 by omega]
    by_cases h : 3 ∣ N
    · rw [ite_eq_left h, ite_eq_left (by omega)]; ring
    · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]

theorem word_out : ∀ ws : List ℤ, (∃ w ∈ ws, w ≠ 0 ∧ w ≠ 1 ∧ w ≠ 2 ∧ w ≠ 3) → word ws = 0
  | [], h => by simp at h
  | w :: ws, ⟨x, hx, h0, h1, h2, h3⟩ => by
    rw [word_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [letter_out h0 h1 h2 h3, zero_mul]
    · rw [word_out ws ⟨x, hx, h0, h1, h2, h3⟩, mul_zero]

/-- The sum over all weights. -/
theorem sum_weights {n : ℕ} (hn : 0 < n) :
    ∑ f : Fin n → Fin 4, ((word (List.ofFn fun i => ((f i : ℕ) : ℤ))).trace +
      if ∀ i, f i = 1 ∨ f i = 2 then corr (∑ i, (f i : ℕ)) else 0) = poincare n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_add_distrib, sum_basic, ← Matrix.trace_sum, sum_word, trace_total, poincare]

end Granular
