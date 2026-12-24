import Granular.Cycle
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Fib.Basic

/-!
# Counting with transfer matrices

The Euler characteristic of the complex of a cycle with vertices `ps` is the polynomial
`∏ (1 - z_p) ∏ (1 - z_p z_q)`, where `p, q` runs over the edges. We write it as the trace of a product of `2 × 2` matrices, one
for each vertex, and compute the sum of the absolute values of its coefficients.

`trc a b c d ps` is the trace of `(a b; c d)` times the product of the matrices, and `cnt n a b c d` is the sum of the
absolute values of its coefficients, if `ps` has `n` elements.
-/

namespace Granular

/-- The Lucas numbers. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

theorem lucas_eq : ∀ n, (lucas n : ℤ) = 2 * Nat.fib (n + 1) - Nat.fib n
  | 0 => by simp [lucas]
  | 1 => by simp [lucas]
  | n + 2 => by
    rw [lucas, Nat.cast_add, lucas_eq n, lucas_eq (n + 1), Nat.fib_add_two (n := n + 1), Nat.fib_add_two (n := n)]
    push_cast; ring

/-! ### The count -/

/-- Sum of `|trace (P * M)|` over all products `M` of `n` transfer matrices, where `P = (a b; c d)`. -/
def cnt : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ
  | 0, a, _, _, d => |a + d|
  | n + 1, a, b, c, d => cnt n a 0 c 0 + cnt n (-a + b) (-a) (-c + d) (-c) + cnt n (-b) (a - b) (-d) (c - d) + cnt n 0 b 0 d

theorem cnt_neg : ∀ (n : ℕ) (a b c d : ℤ), cnt n (-a) (-b) (-c) (-d) = cnt n a b c d
  | 0, a, b, c, d => by rw [cnt, cnt, ← neg_add, abs_neg]
  | n + 1, a, b, c, d => by
    rw [cnt, cnt, ← cnt_neg n a 0 c 0, ← cnt_neg n (-a + b), ← cnt_neg n (-b), ← cnt_neg n 0 b 0 d]
    ring_nf

theorem cnt_zero : ∀ n, cnt n 0 0 0 0 = 0
  | 0 => by simp [cnt]
  | n + 1 => by rw [cnt]; simp [cnt_zero n]

section
variable (r s : ℤ) (n : ℕ)
theorem cnt_A : cnt (n + 1) r 0 s 0 = cnt n r 0 s 0 + cnt n r r s s + cnt n 0 r 0 s := by
  rw [cnt, ← cnt_neg n r r s s]; simp [cnt_zero]
theorem cnt_B : cnt (n + 1) 0 r 0 s = cnt n r 0 s 0 + cnt n r r s s + cnt n 0 r 0 s := by
  rw [cnt, ← cnt_neg n r r s s]; simp [cnt_zero]
theorem cnt_F : cnt (n + 1) r r s s = 2 * cnt n r 0 s 0 + 2 * cnt n 0 r 0 s := by
  rw [cnt, ← cnt_neg n r 0 s 0, ← cnt_neg n 0 r 0 s]; simp; ring
end

theorem cnt_rank_one {r s α β : ℤ} (hA : cnt 1 r 0 s 0 = α) (hF : cnt 1 r r s s = 2 * β) : ∀ n : ℕ,
    cnt (n + 1) r 0 s 0 = 2 ^ n * (α * Nat.fib (n + 1) + β * Nat.fib n) ∧
    cnt (n + 1) 0 r 0 s = 2 ^ n * (α * Nat.fib (n + 1) + β * Nat.fib n) ∧
    cnt (n + 1) r r s s = 2 ^ (n + 1) * (α * Nat.fib n + β * (Nat.fib (n + 1) - Nat.fib n))
  | 0 => by
    have : cnt 1 0 r 0 s = cnt 1 r 0 s 0 := by rw [cnt_A, cnt_B]
    refine ⟨by simp [hA], by simp [this, hA], by simp [hF]⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := cnt_rank_one hA hF n
    rw [cnt_A r s (n + 1), cnt_B r s (n + 1), cnt_F r s (n + 1), h1, h2, h3, Nat.fib_add_two (n := n)]
    push_cast
    refine ⟨by ring, by ring, by ring⟩

theorem cnt_powers : ∀ n : ℕ,
    3 * cnt (n + 1) 1 0 0 1 = 3 * 2 ^ (n + 1) * (2 * Nat.fib (n + 2) - Nat.fib (n + 1)) + 2 ^ (n + 1) + 4 * (-1) ^ n ∧
    3 * cnt (n + 1) (-1) (-1) 1 0 = 3 * 2 ^ n * (Nat.fib (n + 2) + 3 * Nat.fib (n + 1)) + 2 ^ (n + 1) - 2 * (-1) ^ n ∧
    3 * cnt (n + 1) 0 1 (-1) (-1) = 3 * 2 ^ n * (Nat.fib (n + 2) + 3 * Nat.fib (n + 1)) + 2 ^ (n + 1) - 2 * (-1) ^ n
  | 0 => by refine ⟨by simp [cnt], by simp [cnt], by simp [cnt]⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := cnt_powers n
    obtain ⟨a1, a2, -⟩ := cnt_rank_one (r := 1) (s := 0) (α := 2) (β := 1) (by simp [cnt]) (by simp [cnt]) n
    obtain ⟨b1, b2, -⟩ := cnt_rank_one (r := -1) (s := 1) (α := 2) (β := 2) (by simp [cnt]) (by simp [cnt]) n
    obtain ⟨c1, c2, -⟩ := cnt_rank_one (r := 0) (s := 1) (α := 2) (β := 1) (by simp [cnt]) (by simp [cnt]) n
    have e1 : cnt (n + 1) 0 (-1) 0 0 = cnt (n + 1) 0 1 0 0 := by rw [← cnt_neg]; simp
    have e2 : cnt (n + 1) 0 0 (-1) 0 = cnt (n + 1) 0 0 1 0 := by rw [← cnt_neg]; simp
    have e3 : cnt (n + 1) 0 1 0 (-1) = cnt (n + 1) 0 (-1) 0 1 := by rw [← cnt_neg]; simp
    have s1 : cnt (n + 2) 1 0 0 1 = cnt (n + 1) 1 0 0 0 + cnt (n + 1) (-1) (-1) 1 0 + cnt (n + 1) 0 1 (-1) (-1) +
        cnt (n + 1) 0 0 0 1 := by rw [cnt]; norm_num
    have s2 : cnt (n + 2) (-1) (-1) 1 0 = cnt (n + 1) (-1) 0 1 0 + cnt (n + 1) 0 1 (-1) (-1) + cnt (n + 1) 1 0 0 1 +
        cnt (n + 1) 0 (-1) 0 0 := by rw [cnt]; norm_num
    have s3 : cnt (n + 2) 0 1 (-1) (-1) = cnt (n + 1) 0 0 (-1) 0 + cnt (n + 1) 1 0 0 1 + cnt (n + 1) (-1) (-1) 1 0 +
        cnt (n + 1) 0 1 0 (-1) := by rw [cnt]; norm_num
    rw [s1, s2, s3, e1, e2, e3, a1, a2, b1, b2, c1, c2, Nat.fib_add_two (n := n + 1), Nat.fib_add_two (n := n)]
    rw [Nat.fib_add_two (n := n)] at h1 h2 h3
    push_cast at h1 h2 h3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h2 + h3
    · linear_combination h3 + h1
    · linear_combination h1 + h2

theorem cnt_eq (n : ℕ) : 3 * cnt (n + 1) 1 0 0 1 + 4 * (-1) ^ (n + 1) = 3 * 2 ^ (n + 1) * lucas (n + 1) + 2 ^ (n + 1) := by
  rw [(cnt_powers n).1, lucas_eq]; ring

end Granular
