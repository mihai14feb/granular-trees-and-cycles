import Granular.CycleHomology
import Granular.PathDegree

/-!
# The Poincaré polynomial of the homology of cycles

For every weight the Poincaré polynomial of the homology of a cycle is the trace of the product of the transfer matrices, with
a correction if all weights are `1` or `2`. The sum over all weights gives the dimension of the homology in every degree.
-/

namespace Granular
universe u v
open Module SimpleGraph Polynomial Matrix

/-! ### The value at one is the Euler characteristic up to sign -/

section chi
variable {V : Type v} [DecidableEq V]
open Poly

theorem trc_neg (ps : List V) (i j : ℤ) : trc ps (-i) (-i) (-j) (-j) = -trc ps i i j j := by
  rw [trc_lin ps (-i), trc_lin ps i]; push_cast; ring

theorem trc_neg0 (ps : List V) (i j : ℤ) : trc ps (-i) 0 (-j) 0 = -trc ps i 0 j 0 := by
  rw [trc_lin ps (-i), trc_lin ps i]; push_cast; ring

theorem trc_neg1 (ps : List V) (i j : ℤ) : trc ps 0 (-i) 0 (-j) = -trc ps 0 i 0 j := by
  rw [trc_lin ps 0 (-i), trc_lin ps 0 i]; push_cast; ring

omit [DecidableEq V] in
theorem abs_coeff_neg (x : Poly V) (μ : V → ℤ) : |(-x).coeff μ| = |x.coeff μ| := by
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, abs_neg]

theorem trc_zero (ps : List V) : trc ps 0 0 0 0 = 0 := by rw [trc_lin]; simp

theorem coeff_run {i j : ℤ} {e : Fin 3 → ℤ[X]} (e0 : (e 0).eval 1 = |i|) (e1 : (e 1).eval 1 = |j|)
    (e2 : (e 2).eval 1 = |i + j|) : ∀ {ps : List V}, ps.Nodup → ∀ {μ : V → ℤ}, (∀ q ∉ ps, μ q = 0) →
    |(trc ps i 0 j 0).coeff μ| = ((word (ps.map μ) *ᵥ e) 0).eval 1 ∧
    |(trc ps 0 i 0 j).coeff μ| = ((word (ps.map μ) *ᵥ e) 1).eval 1 ∧
    |(trc ps i i j j).coeff μ| = ((word (ps.map μ) *ᵥ e) 2).eval 1
  | [], _, μ, h0 => by
    obtain rfl : μ = 0 := funext fun q => h0 q (by simp)
    simp [trc, coeff_int, e0, e1, e2]
  | p :: ps, hn, μ, h0 => by
    rw [List.nodup_cons] at hn
    have ne : ∀ q ∈ ps, q ≠ p := fun q hq e => hn.1 (e ▸ hq)
    have ih := coeff_run e0 e1 e2 hn.2 (μ := μ - Pi.single p (μ p)) fun q hq => by
      by_cases hqp : q = p
      · subst hqp; simp
      · simpa [hqp] using h0 q (by simp [hqp, hq])
    rw [List.map_congr_left (g := μ) fun q hq => by simp [ne q hq]] at ih
    have hY : ∀ a b c d, ∀ m, Avoid p (![trc ps a 0 c 0, trc ps (-a + b) (-a) (-c + d) (-c), trc ps (-b) (a - b) (-d) (c - d),
        trc ps 0 b 0 d] m) := by
      intro a b c d m; fin_cases m <;> exact avoid_trc hn.1 _ _ _ _
    rw [List.map_cons, word_cons, ← Matrix.mulVec_mulVec]
    generalize word (ps.map μ) *ᵥ e = v at ih ⊢
    obtain ⟨i0, i1, i2⟩ := ih
    simp only [trc]
    by_cases h0 : μ p = 0
    · rw [coeff_four (hY _ _ _ _) μ 0 (by simp [h0]), coeff_four (hY _ _ _ _) μ 0 (by simp [h0]),
        coeff_four (hY _ _ _ _) μ 0 (by simp [h0]), h0, Cx.mv0]
      rw [h0] at i0 i1 i2
      simp only [Matrix.cons_val, trc_zero]
      exact ⟨i0, by simp, i0⟩
    by_cases h1 : μ p = 1
    · rw [coeff_four (hY _ _ _ _) μ 1 (by simp [h1]), coeff_four (hY _ _ _ _) μ 1 (by simp [h1]),
        coeff_four (hY _ _ _ _) μ 1 (by simp [h1]), h1, Cx.mv1]
      rw [h1] at i0 i1 i2
      simp only [Matrix.cons_val, neg_zero, zero_add, add_zero, neg_add_cancel, trc_neg, trc_neg1, abs_coeff_neg, eval_mul,
        eval_X, one_mul]
      exact ⟨i2, i0, i1⟩
    by_cases h2 : μ p = 2
    · rw [coeff_four (hY _ _ _ _) μ 2 (by simp [h2]), coeff_four (hY _ _ _ _) μ 2 (by simp [h2]),
        coeff_four (hY _ _ _ _) μ 2 (by simp [h2]), h2, Cx.mv2]
      rw [h2] at i0 i1 i2
      simp only [Matrix.cons_val, neg_zero, sub_zero, zero_sub, sub_self, trc_neg, trc_neg0, abs_coeff_neg, eval_mul, eval_pow,
        eval_X, one_mul, one_pow]
      exact ⟨i1, i2, i0⟩
    by_cases h3 : μ p = 3
    · rw [coeff_four (hY _ _ _ _) μ 3 (by simp [h3]), coeff_four (hY _ _ _ _) μ 3 (by simp [h3]),
        coeff_four (hY _ _ _ _) μ 3 (by simp [h3]), h3, Cx.mv3]
      rw [h3] at i0 i1 i2
      simp only [Matrix.cons_val, trc_zero, eval_mul, eval_pow, eval_X, one_mul, one_pow]
      exact ⟨by simp, i1, i1⟩
    · have out : ∀ m : Fin 4, μ p ≠ (m : ℕ) := by
        intro m; fin_cases m <;> simp [h0, h1, h2, h3]
      rw [coeff_four_zero (hY _ _ _ _) μ out, coeff_four_zero (hY _ _ _ _) μ out, coeff_four_zero (hY _ _ _ _) μ out,
        letter_out h0 h1 h2 h3, Matrix.zero_mulVec]
      simp

/-- The coefficient of a cycle for a weight with an entry different from `1` and `2`. -/
theorem coeff_cycle {p : V} {ps : List V} (hn : (p :: ps).Nodup) {μ : V → ℤ} (h : ∀ q ∉ p :: ps, μ q = 0) (h1 : μ p ≠ 1)
    (h2 : μ p ≠ 2) : |(trc (p :: ps) 1 0 0 1).coeff μ| = (word ((p :: ps).map μ)).trace.eval 1 := by
  rw [List.nodup_cons] at hn
  have ne : ∀ q ∈ ps, q ≠ p := fun q hq e => hn.1 (e ▸ hq)
  have hμ : ∀ q ∉ ps, (μ - Pi.single p (μ p) : V → ℤ) q = 0 := fun q hq => by
    by_cases hqp : q = p
    · subst hqp; simp
    · simpa [hqp] using h q (by simp [hqp, hq])
  have hm : ps.map (μ - Pi.single p (μ p) : V → ℤ) = ps.map μ := List.map_congr_left fun q hq => by simp [ne q hq]
  have hY : ∀ m, Avoid p (![trc ps 1 0 0 0, trc ps (-1 + 0) (-1) (-0 + 1) (-0), trc ps (-0) (1 - 0) (-1) (0 - 1),
      trc ps 0 0 0 1] m) := by
    intro m; fin_cases m <;> exact avoid_trc hn.1 _ _ _ _
  rw [List.map_cons, word_cons, trc]
  by_cases h0 : μ p = 0
  · have := (coeff_run (i := 1) (j := 0) (e := Cx.end0) (by simp [Cx.end0]) (by simp [Cx.end0]) (by simp [Cx.end0]) hn.2 hμ).1
    rw [hm] at this
    rw [coeff_four hY μ 0 (by simp [h0]), h0, Cx.trace_zero]
    rw [h0] at this
    exact this
  by_cases h3 : μ p = 3
  · have := (coeff_run (i := 0) (j := 1) (e := Cx.end3) (by simp [Cx.end3]) (by simp [Cx.end3]) (by simp [Cx.end3]) hn.2 hμ).2.1
    rw [hm] at this
    rw [coeff_four hY μ 3 (by simp [h3]), h3, Cx.trace_three]
    rw [h3] at this
    exact this
  · have out : ∀ m : Fin 4, μ p ≠ (m : ℕ) := by
      intro m; fin_cases m <;> simp [h0, h1, h2, h3]
    rw [coeff_four_zero hY μ out, letter_out h0 h1 h2 h3, zero_mul]
    simp

end chi

/-! ### Zero or a power of the variable -/

/-- Zero or a power of the variable. -/
def Mon (P : ℤ[X]) : Prop := P = 0 ∨ ∃ d : ℕ, P = X ^ d

theorem Mon.mul {P Q : ℤ[X]} : Mon P → Mon Q → Mon (P * Q)
  | Or.inl h, _ => Or.inl (by rw [h, zero_mul])
  | _, Or.inl h => Or.inl (by rw [h, mul_zero])
  | Or.inr ⟨a, h⟩, Or.inr ⟨b, h'⟩ => Or.inr ⟨a + b, by rw [h, h', pow_add]⟩

theorem mon_zero : Mon 0 := Or.inl rfl
theorem mon_one : Mon 1 := Or.inr ⟨0, by simp⟩
theorem mon_X : Mon X := Or.inr ⟨1, by simp⟩
theorem mon_pow (d : ℕ) : Mon (X ^ d) := Or.inr ⟨d, rfl⟩

theorem mon_run {e : Fin 3 → ℤ[X]} (he : ∀ s, Mon (e s)) : ∀ (ws : List ℤ) (s : Fin 3), Mon ((word ws *ᵥ e) s)
  | [], s => by simpa using he s
  | w :: ws, s => by
    have ih := mon_run he ws
    rw [word_cons, ← Matrix.mulVec_mulVec]
    generalize word ws *ᵥ e = v at ih ⊢
    by_cases h0 : w = 0
    · subst h0; rw [Cx.mv0]; fin_cases s
      exacts [ih 0, mon_zero, ih 0]
    by_cases h1 : w = 1
    · subst h1; rw [Cx.mv1]; fin_cases s
      exacts [mon_X.mul (ih 2), ih 0, mon_X.mul (ih 1)]
    by_cases h2 : w = 2
    · subst h2; rw [Cx.mv2]; fin_cases s
      exacts [(mon_pow 2).mul (ih 1), mon_X.mul (ih 2), mon_X.mul (ih 0)]
    by_cases h3 : w = 3
    · subst h3; rw [Cx.mv3]; fin_cases s
      exacts [mon_zero, (mon_pow 2).mul (ih 1), (mon_pow 2).mul (ih 1)]
    · rw [letter_out h0 h1 h2 h3, Matrix.zero_mulVec]; exact mon_zero

theorem mon_trace {w : ℤ} (h1 : w ≠ 1) (h2 : w ≠ 2) (ws : List ℤ) : Mon (word (w :: ws)).trace := by
  rw [word_cons]
  by_cases h0 : w = 0
  · rw [h0, Cx.trace_zero]
    refine mon_run (fun s => ?_) ws 0
    fin_cases s
    exacts [mon_one, mon_zero, mon_one]
  by_cases h3 : w = 3
  · rw [h3, Cx.trace_three]
    refine mon_run (fun s => ?_) ws 1
    fin_cases s
    exacts [mon_zero, mon_pow 2, mon_pow 2]
  · rw [letter_out h0 h1 h2 h3, zero_mul, Matrix.trace_zero]; exact mon_zero

/-! ### Every weight -/

theorem cons_rest_succ {n : ℕ} (r : Fin (n + 3)) : (r + 1) :: Cx.rest (r + 1) = Cx.rest r ++ [r] := by
  have h : Cx.rest r ++ [r] = (List.range' 1 (n + 3)).map (Cx.vtx r) := by
    rw [List.range'_1_concat, List.map_append, Cx.rest, List.map_singleton, show 1 + (n + 2) = n + 3 by ring, Cx.vtx_last]
  rw [h, Cx.cons_rest, ← Nat.add_zero 1, ← List.map_add_range', List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [Cx.vtx, add_assoc]

/-- The trace does not depend on the first vertex. -/
theorem trace_rotate {n : ℕ} (μ : Fin (n + 3) → ℤ) (r : Fin (n + 3)) :
    (word ((r :: Cx.rest r).map μ)).trace = (word (List.ofFn μ)).trace := by
  have step : ∀ r : Fin (n + 3), (word (((r + 1) :: Cx.rest (r + 1)).map μ)).trace = (word ((r :: Cx.rest r).map μ)).trace := by
    intro r
    rw [cons_rest_succ, List.map_append, word_append, Matrix.trace_mul_comm, ← word_append]; rfl
  have all : ∀ i : ℕ, (word ((Cx.vtx 0 i :: Cx.rest (Cx.vtx 0 i)).map μ)).trace =
      (word (((0 : Fin (n + 3)) :: Cx.rest 0).map μ)).trace := by
    intro i
    induction i with
    | zero => rw [Cx.vtx_zero]
    | succ i ih => rw [Cx.vtx_succ, step, ih]
  obtain ⟨i, -, rfl⟩ := Cx.vtx_surj 0 r
  rw [all, Cx.cons_rest, List.map_map]
  congr 3
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < n + 3 := by simpa using h1
  simp only [List.getElem_map, List.getElem_range', List.getElem_ofFn, Function.comp]
  congr 1
  refine Fin.ext ?_
  simp [Cx.vtx, Nat.mod_eq_of_lt hj]

/-- The degree of the homology of a cycle for a weight with an entry `0` or `3`. -/
theorem cycle_deg {K : Type u} [Field K] {n : ℕ} {μ : Fin (n + 3) → ℤ} {p : Fin (n + 3)} (h : μ p = 0 ∨ μ p = 3) {d : ℕ}
    (hd : (word (List.ofFn μ)).trace.coeff d ≠ 0) : (Cx.gcx K (cycleGraph (n + 3)) Finset.univ).At μ d := by
  intro k hk
  rw [(Cx.cycle_eqv (p - 1)).exact_iff]
  have e : Cx.rest (p - 1) = p :: (List.range' 2 (n + 1)).map (Cx.vtx (p - 1)) := by
    rw [Cx.rest, List.range'_succ, List.map_cons, show Cx.vtx (p - 1) 1 = p by simp [Cx.vtx]]
  have h1 := Cx.nodup_rest (p - 1)
  have h2 := cons_rest_succ (p - 1)
  rw [sub_add_cancel] at h2
  rw [← trace_rotate μ p, h2] at hd
  rw [e] at h1 hd ⊢
  exact Cx.arc_deg (K := K) h1 h d hd k (by simpa using hk)

/-- The Poincaré polynomial of the homology of a cycle in weight `μ`. -/
noncomputable def weightPoly {m : ℕ} (μ : Fin m → ℤ) : ℤ[X] :=
  (word (List.ofFn μ)).trace + if ∀ i, μ i = 1 ∨ μ i = 2 then corr (∑ i, (μ i).toNat) else 0

theorem coeff_corr (N k : ℕ) : (corr N).coeff k = if k = N - (N + 1) / 3 then (if 3 ∣ N then -1 else 1) else 0 := by
  unfold corr
  split_ifs with h1 h2 h2 <;> simp [coeff_X_pow, h2]

/-- **The homology of a cycle in every weight and degree.** -/
theorem finrank_weight (K : Type u) [Field K] {n : ℕ} (μ : Fin (n + 3) → ℤ) (k : ℕ) :
    (finrank K (CycleHomology K n μ k) : ℤ) = (weightPoly μ).coeff k := by
  by_cases hb : ∀ i, μ i = 1 ∨ μ i = 2
  · have hN : ((∑ i, (μ i).toNat : ℕ) : ℤ) = ∑ i, μ i := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (by rcases hb i with h | h <;> omega)
    have hw : word (List.ofFn μ) = letter 1 ^ ∑ i, (μ i).toNat := by
      rw [word_basic _ fun w hw => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw; exact hb i, List.map_ofFn, List.sum_ofFn]; rfl
    rw [weightPoly, ite_eq_left hb, hw, trace_basic, coeff_add, coeff_corr]
    have h1 := cycleGraph_finrank K hb
    have h2 : ∀ k ≠ ∑ i, μ i - (∑ i, μ i + 1) / 3, finrank K (CycleHomology K n μ k) = 0 := fun k hk =>
      finrank_homologyAt_eq_zero (cycleGraph_degree K hb hk)
    rw [← hN] at h1 h2
    generalize ∑ i, (μ i).toNat = N at h1 h2 ⊢
    have hD : ((N - (N + 1) / 3 : ℕ) : ℤ) = (N : ℤ) - ((N : ℤ) + 1) / 3 := by omega
    rw [← hD] at h1 h2
    have h3 : ((3 : ℤ) ∣ (N : ℤ)) ↔ 3 ∣ N := by norm_cast
    by_cases hk : k = N - (N + 1) / 3
    · rw [ite_eq_left hk, hk, h1]
      by_cases h : 3 ∣ N
      · rw [ite_eq_left (h3.2 h), ite_eq_left h, ite_eq_left h, show (3 : ℤ[X]) = C 3 from rfl, coeff_C_mul, coeff_X_pow_self]
        norm_num
      · rw [ite_eq_right fun h' => h (h3.1 h'), ite_eq_right h, ite_eq_right h]; simp
    · rw [ite_eq_right hk, h2 _ (by exact_mod_cast hk)]
      split_ifs with h
      · rw [show (3 : ℤ[X]) = C 3 from rfl, coeff_C_mul, coeff_X_pow, ite_eq_right hk]; simp
      · simp
  · rw [weightPoly, ite_eq_right hb, add_zero]
    push Not at hb
    obtain ⟨p, h1, h2⟩ := hb
    obtain ⟨⟨B, hB⟩, hd, hW⟩ := GraphLie.graded (K := K) (Cx.cycle_chi (K := K) n p)
    have hc : |B.chi μ| = (word (List.ofFn μ)).trace.eval 1 := by
      rw [hB, coeff_cycle (Cx.nodup_rest p) (fun q hq => (hq (Cx.mem_rest p q)).elim) h1 h2, trace_rotate]
    have hm : Mon (word (List.ofFn μ)).trace := by
      rw [← trace_rotate μ p]; exact mon_trace h1 h2 _
    rcases hm with h | ⟨d, h⟩
    · obtain ⟨κ, hκ⟩ := isGranular_cycleGraph K n μ
      have z : ∀ k ≠ κ, finrank K (CycleHomology K n μ k) = 0 := fun k hk => finrank_homologyAt_eq_zero (hκ k hk)
      have e := B.euler hd hW z
      rw [hc, h, eval_zero] at e
      rw [h, coeff_zero]
      by_cases hk : (k : ℤ) = κ
      · rw [hk]; exact e
      · exact_mod_cast z k hk
    · have h03 : μ p = 0 ∨ μ p = 3 := by
        by_contra h'
        push Not at h'
        have : word (List.ofFn μ) = 0 := word_out _ ⟨μ p, List.mem_ofFn.2 ⟨p, rfl⟩, h'.1, h1, h2, h'.2⟩
        rw [this, Matrix.trace_zero] at h
        exact pow_ne_zero d X_ne_zero h.symm
      have z : ∀ k ≠ (d : ℤ), finrank K (CycleHomology K n μ k) = 0 := fun k hk =>
        finrank_homologyAt_eq_zero ((gcx_exact_iff μ k).1 (cycle_deg h03 (by rw [h]; simp) k hk))
      have e := B.euler hd hW z
      rw [hc, h, eval_pow, eval_X, one_pow] at e
      rw [h, coeff_X_pow]
      split_ifs with hk
      · rw [hk]; exact e
      · exact_mod_cast z k (by exact_mod_cast hk)

/-! ### The sum over all weights -/

/-- The weights that occur. -/
def emb {m : ℕ} (f : Fin m → Fin 4) : Fin m → ℤ := fun i => ((f i : ℕ) : ℤ)

theorem emb_injective {m : ℕ} : Function.Injective (emb (m := m)) := fun f g h =>
  funext fun i => Fin.ext (by simpa [emb] using congrFun h i)

theorem weightPoly_out {m : ℕ} {μ : Fin m → ℤ} (h : ¬ ∃ f, emb f = μ) : weightPoly μ = 0 := by
  have : ∃ i, μ i ≠ 0 ∧ μ i ≠ 1 ∧ μ i ≠ 2 ∧ μ i ≠ 3 := by
    by_contra h'
    refine h ⟨fun i => ⟨(μ i).toNat, ?_⟩, funext fun i => ?_⟩
    · by_contra; exact h' ⟨i, by omega⟩
    · have : 0 ≤ μ i := by by_contra; exact h' ⟨i, by omega⟩
      simpa [emb] using this
  obtain ⟨i, h0, h1, h2, h3⟩ := this
  rw [weightPoly, word_out _ ⟨μ i, List.mem_ofFn.2 ⟨i, rfl⟩, h0, h1, h2, h3⟩, Matrix.trace_zero,
    ite_eq_right fun h => (h i).elim h1 h2, add_zero]

theorem sum_weightPoly {m : ℕ} (hm : 0 < m) (k : ℕ) : ∑ᶠ μ : Fin m → ℤ, (weightPoly μ).coeff k = (poincare m).coeff k := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image emb), Finset.sum_image fun f _ g _ h => emb_injective h,
    ← finsetSum_coeff, ← sum_weights hm]
  · refine congrArg (fun P : ℤ[X] => P.coeff k) (Finset.sum_congr rfl fun f _ => ?_)
    rw [weightPoly]
    have h : (∀ i, emb f i = 1 ∨ emb f i = 2) ↔ ∀ i, f i = 1 ∨ f i = 2 := by
      refine forall_congr' fun i => ?_
      generalize hx : f i = x
      simp only [emb, hx]
      fin_cases x <;> simp
    simp only [h]
    rfl
  · intro μ hμ
    by_contra h
    refine hμ ?_
    change (weightPoly μ).coeff k = 0
    rw [weightPoly_out (by simpa using h), coeff_zero]

/-! ### The homology in one degree -/

/-- The homology of the Lie algebra of a graph in degree `k`: cycles in the `k`-th exterior power modulo boundaries. -/
abbrev DegreeHomology (K : Type u) {V : Type v} [Field K] (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) : Type _ :=
  ↥(LinearMap.ker (GraphLie.d (K := K) (G := G)) ⊓ ⋀[K]^k (GraphLie K G)) ⧸
    ((⋀[K]^(k + 1) (GraphLie K G)).map GraphLie.d).submoduleOf (LinearMap.ker GraphLie.d ⊓ ⋀[K]^k (GraphLie K G))

theorem deg_piece (K : Type u) {V : Type v} [Field K] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) :
    GB.deg (GraphLie.piece K G) () (k : ℤ) = ⋀[K]^k (GraphLie K G) := by
  have mem : ∀ l : List (V ⊕ G.edgeSet), GraphLie.mono K l ∈ GB.deg (GraphLie.piece K G) () (l.length : ℤ) := fun l =>
    Submodule.mem_iSup_of_mem (l.map GraphLie.wt).sum (Submodule.subset_span ⟨l, rfl, rfl, rfl⟩)
  apply le_antisymm
  · refine iSup_le fun μ => Submodule.span_le.2 ?_
    rintro _ ⟨l, -, hl, rfl⟩
    obtain rfl : l.length = k := by exact_mod_cast hl
    clear hl mem
    induction l with
    | nil => simp [GraphLie.mono]
    | cons g l ih =>
      rw [mono_cons, List.length_cons, SetLike.mem_coe, ExteriorAlgebra.exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul ⟨_, rfl⟩ ih
  · induction k with
    | zero =>
      rw [ExteriorAlgebra.exteriorPower, pow_zero]
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hx
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (by simpa [GraphLie.mono] using mem [])
    | succ k ih =>
      rw [ExteriorAlgebra.exteriorPower, pow_succ', Submodule.mul_le]
      rintro _ ⟨a, rfl⟩ y hy
      replace hy : y ∈ ⨆ μ, GraphLie.piece K G μ k := ih hy
      induction hy using Submodule.iSup_induction' with
      | mem μ y hy =>
        rw [GraphLie.piece] at hy
        induction hy using Submodule.span_induction with
        | mem y h =>
          obtain ⟨l, -, hl, rfl⟩ := h
          obtain rfl : l.length = k := by exact_mod_cast hl
          refine Finsupp.induction_linear (motive := fun a : (V ⊕ G.edgeSet) →₀ K =>
            ExteriorAlgebra.ι K (show GraphLie K G from a) * GraphLie.mono K l ∈ GB.deg (GraphLie.piece K G) () _) a ?_ ?_ ?_
          · change ExteriorAlgebra.ι K (0 : GraphLie K G) * _ ∈ _
            rw [map_zero, zero_mul]; exact Submodule.zero_mem _
          · intro a b ha hb
            change ExteriorAlgebra.ι K ((show GraphLie K G from a) + (show GraphLie K G from b)) * _ ∈ _
            rw [map_add, add_mul]; exact Submodule.add_mem _ ha hb
          · intro g c
            have e : (show GraphLie K G from Finsupp.single g c) = c • GraphLie.basis K g := by
              change Finsupp.single g c = c • Finsupp.single g (1 : K); simp
            rw [e, map_smul, smul_mul_assoc, ← mono_cons]
            exact Submodule.smul_mem _ _ (mem (g :: l))
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
        | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz

/-- **The Betti numbers of cycles.** Over every field the homology of the Lie algebra of the cycle with `n + 3` vertices has in
degree `k` the dimension given by the coefficient of `X ^ k` in `poincare (n + 3)`. -/
theorem cycleGraph_poincare (K : Type u) [Field K] (n k : ℕ) :
    (finrank K (DegreeHomology K (cycleGraph (n + 3)) k) : ℤ) = (poincare (n + 3)).coeff k := by
  obtain ⟨⟨B, -⟩, hd, hW⟩ := GraphLie.graded (K := K) (Cx.cycle_chi (K := K) n 0)
  have h := B.finrank_deg hd hW k
  have e : ∀ P Q : Submodule K (ExteriorAlgebra K (GraphLie K (cycleGraph (n + 3)))),
      GB.deg (GraphLie.piece K (cycleGraph (n + 3))) () (k : ℤ) = P →
      GB.deg (GraphLie.piece K (cycleGraph (n + 3))) () ((k : ℤ) + 1) = Q →
      finrank K (HomologyAt GraphLie.d (GB.deg (GraphLie.piece K (cycleGraph (n + 3)))) () k) =
        finrank K (↥(LinearMap.ker (GraphLie.d (K := K)) ⊓ P) ⧸ (Q.map GraphLie.d).submoduleOf (LinearMap.ker GraphLie.d ⊓ P)) := by
    rintro _ _ rfl rfl; rfl
  rw [← e _ _ (deg_piece K _ k) (by have := deg_piece K (cycleGraph (n + 3)) (k + 1); push_cast at this; exact this), h,
    ← sum_weightPoly (by omega)]
  have fin : (Function.support fun μ : Fin (n + 3) → ℤ => finrank K (CycleHomology K n μ k)).Finite := by
    refine (Set.finite_range emb).subset fun μ hμ => ?_
    by_contra h'
    refine hμ ?_
    have := finrank_weight K μ k
    rw [weightPoly_out (μ := μ) (by simpa using h'), coeff_zero] at this
    exact_mod_cast this
  rw [← finsum_congr fun μ => finrank_weight K μ k]
  exact map_finsum (Nat.castAddMonoidHom ℤ) fin

/-- The first part of the formula at `X = 1`. -/
theorem lucasPoly_eval : ∀ n, (lucasPoly n).eval 1 = 2 ^ n * lucas n
  | 0 => by simp [lucasPoly, lucas]
  | 1 => by simp [lucasPoly, lucas]
  | n + 2 => by
    rw [lucasPoly, lucas, eval_add, eval_mul, eval_mul, lucasPoly_eval n, lucasPoly_eval (n + 1)]
    simp; ring

/-- The polynomial for the triangle, as a test of the definition. -/
theorem poincare_three : poincare 3 = 1 + 3 * X + 8 * X ^ 2 + 12 * X ^ 3 + 8 * X ^ 4 + 3 * X ^ 5 + X ^ 6 := by
  have h : ∀ N, corr N = if 3 ∣ N then -X ^ (N - (N + 1) / 3) else X ^ (N - (N + 1) / 3) := fun _ => rfl
  simp only [poincare, lucasPoly, Finset.sum_range_succ, Finset.sum_range_zero, h]
  norm_num [Nat.choose]
  ring

end Granular
