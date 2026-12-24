import Granular.Betti
import Granular.Main

/-!
# The homology of cycles

The homology of the Lie algebra of a cycle: the dimension in every weight with entries `1` and `2`, and the total dimension.
-/

namespace Granular
universe u v
open Module SimpleGraph GraphLie
variable (K : Type u) [Field K]

/-- The homology of the cycle with `n + 3` vertices in weight `μ` and degree `k`. -/
abbrev CycleHomology (n : ℕ) (μ : Fin (n + 3) → ℤ) (k : ℤ) : Type u :=
  HomologyAt (GraphLie.d (K := K) (G := cycleGraph (n + 3))) (piece K (cycleGraph (n + 3))) μ k

/-- If all weights are `1` or `2` and their sum is `N`, the homology of the cycle in degree `N - (N + 1) / 3` has dimension
`2` if `3` divides `N`, and `1` otherwise. By `cycleGraph_degree` the homology vanishes in all other degrees. -/
theorem cycleGraph_finrank {n : ℕ} {μ : Fin (n + 3) → ℤ} (h : ∀ i, μ i = 1 ∨ μ i = 2) :
    finrank K (CycleHomology K n μ (∑ i, μ i - (∑ i, μ i + 1) / 3)) = if 3 ∣ ∑ i, μ i then 2 else 1 := by
  obtain ⟨⟨B, hB⟩, hd, hW⟩ := graded (K := K) (Cx.cycle_chi (K := K) n 0)
  have e := B.euler hd hW fun k hk => finrank_homologyAt_eq_zero (cycleGraph_degree K h hk)
  have hs : (((((0 : Fin (n + 3)) :: Cx.rest 0).map fun q => (μ q).toNat).sum : ℕ) : ℤ) = ∑ i, μ i := by
    have hp : ((0 : Fin (n + 3)) :: Cx.rest 0).Perm (Finset.univ : Finset (Fin (n + 3))).toList :=
      (List.perm_ext_iff_of_nodup (Cx.nodup_rest 0) (Finset.nodup_toList _)).2 fun x => by simpa using Cx.mem_rest 0 x
    rw [(hp.map _).sum_eq, Finset.sum_map_toList, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (by rcases h i with h | h <;> omega)
  rw [hB, Poly.coeff_trc (Cx.nodup_rest 0) (fun q _ => h q) (fun q hq => (hq (Cx.mem_rest 0 q)).elim), Poly.tr3_one] at e
  rw [← hs]
  have e' : finrank K (CycleHomology K n μ (∑ i, μ i - (∑ i, μ i + 1) / 3)) =
      if 3 ∣ (((0 : Fin (n + 3)) :: Cx.rest 0).map fun q => (μ q).toNat).sum then 2 else 1 := by
    exact_mod_cast e
  rw [hs, e']
  congr 1
  rw [← hs]
  exact propext (by norm_cast)

/-- **The total homology of a cycle.** For the cycle with `m = n + 3` vertices the dimension is
`2 ^ m * L m + (2 ^ m - 4 * (-1) ^ m) / 3`, where `L` are the Lucas numbers. -/
theorem cycleGraph_total (n : ℕ) :
    3 * (finrank K (TotalHomology (GraphLie.d (K := K) (G := cycleGraph (n + 3)))) : ℤ) + 4 * (-1) ^ (n + 3) =
      3 * 2 ^ (n + 3) * lucas (n + 3) + 2 ^ (n + 3) := by
  obtain ⟨⟨B, hB⟩, hd, hW⟩ := graded (K := K) (Cx.cycle_chi (K := K) n 0)
  have e := B.total hd hW fun μ => (isGranular_cycleGraph K n μ).imp fun κ hκ k hk => finrank_homologyAt_eq_zero (hκ k hk)
  simp only [hB] at e
  change _ = Poly.l1 _ at e
  rw [e, Poly.l1_trc (Cx.nodup_rest 0), show ((0 : Fin (n + 3)) :: Cx.rest 0).length = n + 2 + 1 by simp [Cx.rest]]
  exact cnt_eq (n + 2)

/-- The same formula as a closed expression. -/
theorem cycleGraph_total' (n : ℕ) :
    (finrank K (TotalHomology (GraphLie.d (K := K) (G := cycleGraph (n + 3)))) : ℤ) =
      2 ^ (n + 3) * lucas (n + 3) + (2 ^ (n + 3) - 4 * (-1) ^ (n + 3)) / 3 := by
  have h := cycleGraph_total K n
  generalize (finrank K (TotalHomology (GraphLie.d (K := K) (G := cycleGraph (n + 3)))) : ℤ) = x at *
  generalize (2 : ℤ) ^ (n + 3) = a at *
  generalize (-1 : ℤ) ^ (n + 3) = b at *
  rw [mul_assoc] at h
  generalize a * (lucas (n + 3) : ℤ) = c at *
  omega

end Granular
