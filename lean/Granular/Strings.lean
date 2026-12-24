import Granular.Complex

/-!
# Cones and strings

`cone u C` is the piece of `C` with one more leaf attached to `u`, where the leaf has weight one: the leaf is covered
either by its own variable or by the variable of its edge. `cones u a C` has `a` such leaves.

`str n u C` is a "string" of length `n + 1`: copies of `C` in the levels `0, …, n`, joined by `ann u`. Over a field in
which `1, …, a` are invertible, `cones u a C` splits into the strings `str (a - 2 i) u C`, shifted by `i`
(`exact_cones`). This is an explicit form of the decomposition of the `a`-th tensor power of the two-dimensional
representation of `sl₂`.
-/

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]
namespace Cx

/-- One more leaf of weight one at `u`. -/
@[reducible] def cone (u : V) (C : Cx K V) : Cx K V where
  M := C.M × C.M
  d := LinearMap.prod (C.d ∘ₗ LinearMap.fst K C.M C.M)
    (C.d ∘ₗ LinearMap.snd K C.M C.M + C.ann u ∘ₗ LinearMap.fst K C.M C.M)
  ann v := LinearMap.prodMap (C.ann v) (C.ann v)
  W μ k := (C.W μ k).prod (C.W (μ - Pi.single u 1) k)
  dd := by rintro ⟨m, n⟩; simp [C.dd, C.da]
  da := by rintro v ⟨m, n⟩; simp [C.da, C.aa u v m, add_comm]
  aa := by rintro v w ⟨m, n⟩; simp [C.aa v w]
  a2 := by rintro v ⟨m, n⟩; simp [C.a2]
  dW := by
    rintro μ k ⟨m, n⟩ ⟨hm, hn⟩
    exact ⟨C.dW hm, Submodule.add_mem _ (C.dW hn) (C.aW u hm)⟩
  aW := by
    rintro μ k ⟨m, n⟩ v ⟨hm, hn⟩
    exact ⟨C.aW v hm, mem_congr (C.aW v hn) (by abel) rfl⟩

/-- `a` more leaves of weight one at `u`. -/
def cones (u : V) : ℕ → Cx K V → Cx K V
  | 0, C => C
  | a + 1, C => cone u (cones u a C)

/-- The string of the levels `0, …, n`. -/
@[reducible] def str (n : ℤ) (u : V) (C : Cx K V) : Cx K V where
  M := ℕ → C.M
  d := LinearMap.pi fun j => C.d ∘ₗ LinearMap.proj j +
    if 1 ≤ j ∧ (j : ℤ) ≤ n then C.ann u ∘ₗ LinearMap.proj (j - 1) else 0
  ann v := LinearMap.pi fun j => C.ann v ∘ₗ LinearMap.proj j
  W μ k :=
    { carrier := {f | ∀ j : ℕ, f j ∈ C.W (μ - Pi.single u (j : ℤ)) k ∧ (n < j → f j = 0)}
      add_mem' := fun {f g} hf hg j =>
        ⟨Submodule.add_mem _ (hf j).1 (hg j).1, fun h => by simp [(hf j).2 h, (hg j).2 h]⟩
      zero_mem' := fun j => ⟨Submodule.zero_mem _, fun _ => rfl⟩
      smul_mem' := fun c f hf j => ⟨Submodule.smul_mem _ c (hf j).1, fun h => by simp [(hf j).2 h]⟩ }
  dd := by
    intro f; funext j
    by_cases h : 1 ≤ j ∧ (j : ℤ) ≤ n
    · simp only [LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply, ite_eq_left h, map_add, C.dd,
        C.da, zero_add]
      split_ifs <;> simp [C.a2]
    · simp [h, C.dd]
  da := by
    intro v f; funext j
    by_cases h : 1 ≤ j ∧ (j : ℤ) ≤ n
    · simp [h, C.da, C.aa u v, add_comm]
    · simp [h, C.da]
  aa := by intro v w f; funext j; simp [C.aa v w]
  a2 := by intro v f; funext j; simp [C.a2]
  dW := by
    intro μ k f hf j
    by_cases h : 1 ≤ j ∧ (j : ℤ) ≤ n
    · refine ⟨?_, fun h' => absurd h.2 (by omega)⟩
      have h1 := C.aW u (hf (j - 1)).1
      have e : μ - Pi.single u ((j - 1 : ℕ) : ℤ) - Pi.single u 1 = μ - Pi.single u (j : ℤ) := by
        rw [sub_sub, ← Pi.single_add]; congr 2; omega
      rw [e] at h1
      simpa [h] using Submodule.add_mem _ (C.dW (hf j).1) h1
    · refine ⟨by simpa [h] using C.dW (hf j).1, fun h' => by simp [h, (hf j).2 h']⟩
  aW := by
    intro μ k f v hf j
    exact ⟨mem_congr (C.aW v (hf j).1) (by abel) rfl, fun h => by simp [(hf j).2 h]⟩

theorem str_d (n : ℤ) (u : V) (C : Cx K V) (f : ℕ → C.M) (j : ℕ) :
    (C.str n u).d f j = C.d (f j) + if 1 ≤ j ∧ (j : ℤ) ≤ n then C.ann u (f (j - 1)) else 0 := by
  by_cases h : 1 ≤ j ∧ (j : ℤ) ≤ n <;> simp [h]

theorem str_mem {n : ℤ} {u : V} {C : Cx K V} {μ k} {f : ℕ → C.M} :
    f ∈ (C.str n u).W μ k ↔ ∀ j : ℕ, f j ∈ C.W (μ - Pi.single u (j : ℤ)) k ∧ (n < j → f j = 0) := Iff.rfl

theorem str_d_zero (n : ℤ) (u : V) (C : Cx K V) (f : ℕ → C.M) : (C.str n u).d f 0 = C.d (f 0) := by
  rw [str_d]; simp

theorem str_d_succ (n : ℤ) (u : V) (C : Cx K V) (f : ℕ → C.M) (j : ℕ) :
    (C.str n u).d f (j + 1) = C.d (f (j + 1)) + if (j : ℤ) + 1 ≤ n then C.ann u (f j) else 0 := by
  rw [str_d]; simp

theorem str_zero_of {n : ℤ} {u : V} {C : Cx K V} {f : ℕ → C.M} (h : (C.str n u).d f = 0) : C.d (f 0) = 0 := by
  have := congrFun h 0; rwa [str_d_zero] at this

theorem str_succ_of {n : ℤ} {u : V} {C : Cx K V} {f : ℕ → C.M} (h : (C.str n u).d f = 0) {j : ℕ} (hj : (j : ℤ) + 1 ≤ n) :
    C.d (f (j + 1)) = -C.ann u (f j) := by
  have := congrFun h (j + 1); rw [str_d_succ, ite_eq_left hj] at this
  exact eq_neg_of_add_eq_zero_left this

theorem str_d_ext {n : ℤ} {u : V} {C : Cx K V} {y z : ℕ → C.M} (h0 : C.d (y 0) = z 0)
    (h1 : ∀ j : ℕ, (j : ℤ) + 1 ≤ n → C.d (y (j + 1)) + C.ann u (y j) = z (j + 1))
    (h2 : ∀ j : ℕ, ¬ (j : ℤ) + 1 ≤ n → C.d (y (j + 1)) = z (j + 1)) : (C.str n u).d y = z := by
  funext j
  cases j with
  | zero => rw [str_d_zero, h0]
  | succ j =>
    rw [str_d_succ]
    by_cases h : (j : ℤ) + 1 ≤ n
    · rw [ite_eq_left h, h1 j h]
    · rw [ite_eq_right h, add_zero, h2 j h]

theorem str_cycle {n : ℤ} {u : V} {C : Cx K V} {y : ℕ → C.M} (h0 : C.d (y 0) = 0)
    (h1 : ∀ j : ℕ, (j : ℤ) + 1 ≤ n → C.d (y (j + 1)) + C.ann u (y j) = 0)
    (h2 : ∀ j : ℕ, ¬ (j : ℤ) + 1 ≤ n → C.d (y (j + 1)) = 0) : (C.str n u).d y = 0 :=
  str_d_ext (z := 0) h0 h1 h2

theorem single_succ (u : V) (j : ℕ) :
    (Pi.single u (((j + 1 : ℕ)) : ℤ) : V → ℤ) = Pi.single u (j : ℤ) + Pi.single u 1 := by
  rw [← Pi.single_add]; push_cast; rfl

/-- A string without levels is zero. -/
theorem exact_str_neg (u : V) (C : Cx K V) {n : ℤ} (h : n < 0) (μ k) : (C.str n u).Exact μ k := by
  intro z hz _
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  funext j; rw [map_zero, (hz j).2 (by omega)]; rfl

/-- A string with one level is the complex itself. -/
theorem exact_of_str_zero {u : V} {C : Cx K V} {μ k} (H : (C.str 0 u).Exact μ k) : C.Exact μ k := by
  intro z hz dz
  obtain ⟨y, hy, dy⟩ := H (fun j => if j = 0 then z else 0) (by
    intro j
    by_cases h : j = 0
    · subst h; simpa using hz
    · simp [h]) (by
    funext j
    rw [str_d]
    change _ = (0 : C.M)
    by_cases h : j = 0
    · subst h; simpa using dz
    · have : ¬ (1 ≤ j ∧ (j : ℤ) ≤ 0) := by omega
      simp [h])
  refine ⟨y 0, by simpa using (hy 0).1, ?_⟩
  have := congrFun dy 0
  rw [str_d] at this
  simpa using this

/-- One leaf turns a string of length `n + 1` into strings of the lengths `n + 2` and `n`. -/
theorem exact_str_cone {u : V} {C : Cx K V} {n : ℤ} (hn : 0 ≤ n) (hK : ((n + 1 : ℤ) : K) ≠ 0) {μ k}
    (H1 : (C.str (n + 1) u).Exact μ k) (H2 : (C.str (n - 1) u).Exact (μ - Pi.single u 1) k) :
    ((C.cone u).str n u).Exact μ k := by
  intro z hz dz
  set c : K := ((n + 1 : ℤ) : K)⁻¹ with hc
  have hc1 : c * ((n : K) + 1) = 1 := by rw [hc]; push_cast at hK ⊢; exact inv_mul_cancel₀ hK
  have ef0 : C.d (z 0).1 = 0 := congrArg Prod.fst (str_zero_of dz)
  have eg0 : C.d (z 0).2 = -C.ann u (z 0).1 := eq_neg_of_add_eq_zero_left (congrArg Prod.snd (str_zero_of dz))
  have ef : ∀ j : ℕ, (j : ℤ) + 1 ≤ n → C.d (z (j + 1)).1 = -C.ann u (z j).1 :=
    fun j hj => congrArg Prod.fst (str_succ_of dz hj)
  have eg : ∀ j : ℕ, (j : ℤ) + 1 ≤ n → C.d (z (j + 1)).2 = -C.ann u (z (j + 1)).1 - C.ann u (z j).2 := by
    intro j hj
    have h2 : C.d (z (j + 1)).2 + C.ann u (z (j + 1)).1 = -C.ann u (z j).2 := congrArg Prod.snd (str_succ_of dz hj)
    linear_combination (norm := module) h2
  have z0 : ∀ j : ℕ, n < j → z j = 0 := fun j => (hz j).2
  have m1 : ∀ j : ℕ, (z (j + 1)).1 ∈ C.W (μ - Pi.single u (j : ℤ) - Pi.single u 1) k := fun j =>
    mem_congr (hz (j + 1)).1.1 (by rw [single_succ]; abel) rfl
  have m2 : ∀ j : ℕ, (z j).2 ∈ C.W (μ - Pi.single u (j : ℤ) - Pi.single u 1) k := fun j => (hz j).1.2
  -- the relation for `ef` with a coefficient that vanishes at the top level
  have F : ∀ j : ℕ, (j : ℤ) ≤ n →
      ((n : K) - j) • C.d (z (j + 1)).1 = -(((n : K) - j) • C.ann u (z j).1) := by
    intro j hj
    rcases hj.lt_or_eq with h | h
    · rw [ef j (by omega), smul_neg]
    · have : (n : K) = (j : K) := by rw [← h]; simp
      simp [this]
  let A : ℕ → C.M := fun j => match j with
    | 0 => (z 0).1
    | j + 1 => c • (((n : K) - j) • (z (j + 1)).1 + (z j).2)
  let B : ℕ → C.M := fun j => if (j : ℤ) < n then c • (((j : K) + 1) • (z (j + 1)).1 - (z j).2) else 0
  obtain ⟨a, ha, da⟩ := H1 A (by
    intro j
    cases j with
    | zero => exact ⟨(hz 0).1.1, fun h => by simp at h; omega⟩
    | succ j =>
      refine ⟨mem_congr (Submodule.smul_mem _ c (Submodule.add_mem _ (Submodule.smul_mem _ _ (m1 j)) (m2 j)))
        (by rw [single_succ]; abel) rfl, fun h => ?_⟩
      push_cast at h
      simp [A, z0 (j + 1) (by push_cast; omega), z0 j (by omega)]) (by
    refine str_cycle ef0 ?_ ?_
    · intro j hj
      cases j with
      | zero =>
        have h := F 0 (by simpa using hn)
        simp only [A, map_smul, map_add, eg0]
        linear_combination (norm := module) c • h - hc1 • C.ann u (z 0).1
      | succ i =>
        push_cast at hj
        have h := F (i + 1) (by push_cast; omega)
        push_cast at h
        simp only [A, map_smul, map_add, eg i (by omega)]
        push_cast
        linear_combination (norm := module) c • h
    · intro j hj
      push_cast at hj
      simp [A, z0 (j + 1) (by push_cast; omega), z0 j (by omega)])
  obtain ⟨b, hb, db⟩ := H2 B (by
    intro j
    by_cases h : (j : ℤ) < n
    · refine ⟨?_, fun h' => by omega⟩
      simp only [B, ite_eq_left h]
      exact mem_congr (Submodule.smul_mem _ c (Submodule.sub_mem _ (Submodule.smul_mem _ _ (m1 j)) (m2 j))) (by abel) rfl
    · simp [B, h]) (by
    refine str_cycle ?_ ?_ ?_
    · by_cases h : (0 : ℤ) < n
      · have h1 := ef 0 (by push_cast; omega)
        simp only [B, Nat.cast_zero, h, ite_true, map_smul, map_sub, eg0, h1]
        module
      · simp [B, h]
    · intro j hj
      have h1 := ef (j + 1) (by push_cast; omega)
      simp only [B, ite_eq_left (show ((j + 1 : ℕ) : ℤ) < n by push_cast; omega), ite_eq_left (show (j : ℤ) < n by omega),
        map_smul, map_sub, eg j (by omega), h1]
      push_cast
      module
    · intro j hj
      simp [B, show ¬ (j : ℤ) + 1 < n by omega])
  let b' : ℕ → C.M := fun j => match j with
    | 0 => 0
    | j + 1 => b j
  have EA : ∀ j : ℕ, (j : ℤ) ≤ n → C.d (a (j + 1)) + C.ann u (a j) = A (j + 1) := by
    intro j hj
    have := congrFun da (j + 1); rwa [str_d_succ, ite_eq_left (by omega)] at this
  have EA0 : C.d (a 0) = (z 0).1 := by
    have := congrFun da 0; rwa [str_d_zero] at this
  have EB : ∀ j : ℕ, (j : ℤ) < n → C.d (b j) + C.ann u (b' j) = B j := by
    intro j hj
    cases j with
    | zero => have := congrFun db 0; rw [str_d_zero] at this; simpa [b'] using this
    | succ j => have := congrFun db (j + 1); rwa [str_d_succ, ite_eq_left (by push_cast at hj; omega)] at this
  have FB : ∀ j : ℕ, (j : ℤ) ≤ n → ((j : K) - n) • (C.d (b j) + C.ann u (b' j)) =
      ((j : K) - n) • c • (((j : K) + 1) • (z (j + 1)).1 - (z j).2) := by
    intro j hj
    rcases hj.lt_or_eq with h | h
    · rw [EB j h]; simp only [B, ite_eq_left h]
    · have : (n : K) = (j : K) := by rw [← h]; simp
      simp [this]
  refine ⟨fun j => if (j : ℤ) ≤ n then (a j + b' j, ((j : K) + 1) • a (j + 1) + ((j : K) - n) • b j) else 0, ?_, ?_⟩
  · intro j
    by_cases h : (j : ℤ) ≤ n
    · refine ⟨?_, fun h' => by omega⟩
      simp only [ite_eq_left h]
      refine ⟨Submodule.add_mem _ (ha j).1 ?_, Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)⟩
      · cases j with
        | zero => exact Submodule.zero_mem _
        | succ j => exact mem_congr (hb j).1 (by rw [single_succ]; abel) rfl
      · exact mem_congr (ha (j + 1)).1 (by rw [single_succ]; abel) rfl
      · exact mem_congr (hb j).1 (by abel) rfl
    · simp [h]
  · refine str_d_ext ?_ ?_ ?_
    · have h1 := EA 0 (by simpa using hn)
      have h2 := FB 0 (by simpa using hn)
      simp only [Nat.cast_zero, hn, ite_true]
      refine Prod.ext ?_ ?_
      · simpa [b'] using EA0
      · simp only [A, b'] at h1 h2
        change C.d (_ • a 1 + _ • b 0) + C.ann u (a 0 + b' 0) = _
        simp only [b', map_add, map_smul, map_zero] at h2 ⊢
        push_cast at h1 h2 ⊢
        linear_combination (norm := module) h1 + h2 + hc1 • (z 0).2
    · intro j hj
      have h1 := EA j (by omega)
      have h2 := EB j (by omega)
      have h3 := EA (j + 1) (by push_cast; omega)
      have h4 := FB (j + 1) (by push_cast; omega)
      simp only [ite_eq_left (show ((j + 1 : ℕ) : ℤ) ≤ n by push_cast; omega), ite_eq_left (show (j : ℤ) ≤ n by omega)]
      simp only [A, B, ite_eq_left (show (j : ℤ) < n by omega)] at h1 h2 h3 h4
      refine Prod.ext ?_ ?_
      · change C.d (a (j + 1) + b j) + C.ann u (a j + b' j) = _
        simp only [map_add]
        linear_combination (norm := module) h1 + h2 + hc1 • (z (j + 1)).1
      · change C.d (_ • a (j + 1 + 1) + _ • b (j + 1)) + C.ann u (a (j + 1) + b' (j + 1)) +
          C.ann u (_ • a (j + 1) + _ • b j) = _
        simp only [b', map_add, map_smul] at h4 ⊢
        push_cast at h3 h4 ⊢
        linear_combination (norm := module) ((j : K) + 2) • h3 + h4 + hc1 • (z (j + 1)).2
    · intro j hj
      simp [show ¬ (j : ℤ) + 1 ≤ n by omega, z0 (j + 1) (by push_cast; omega)]

end Cx
end Granular
