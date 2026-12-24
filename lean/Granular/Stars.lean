import Granular.Strings

/-!
# A new vertex with leaves

Let `u` be a new vertex. We describe the homology of `cones u a T`, that is of `T` with `a` more leaves at `u`, where `T`
is either `X` with the isolated vertex `u` (`star`) or `X` with `u` joined to a vertex `w` of `X` (`edge`). By
`exact_cones` it is enough to do this for the strings `str p u T`, where only a few levels are not zero.
-/

set_option linter.unusedSimpArgs false

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]
namespace Cx

theorem exact_str_cones {u : V} {C : Cx K V} {k : ℤ} (a : ℕ) : ∀ (n : ℤ), -1 ≤ n →
    (∀ m : ℕ, 0 < m → (m : ℤ) ≤ n + a → (m : K) ≠ 0) → ∀ μ,
    (∀ i : ℕ, i ≤ a → 0 ≤ n + a - 2 * i → (C.str (n + a - 2 * i) u).Exact (μ - Pi.single u (i : ℤ)) k) →
    ((C.cones u a).str n u).Exact μ k := by
  induction a with
  | zero =>
    intro n hn _ μ H
    by_cases h : 0 ≤ n
    · simpa [cones] using H 0 le_rfl (by simpa using h)
    · exact exact_str_neg _ _ (by omega) _ _
  | succ a ih =>
    intro n hn hK μ H
    by_cases h : 0 ≤ n
    · refine exact_str_cone h ?_ (ih (n + 1) (by omega) (fun m h1 h2 => hK m h1 (by push_cast; omega)) μ ?_)
        (ih (n - 1) (by omega) (fun m h1 h2 => hK m h1 (by push_cast; omega)) _ ?_)
      · have := hK (n + 1).toNat (by omega) (by push_cast; omega)
        rwa [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)] at this
      · intro i h1 h2
        have := H i (by omega) (by push_cast; omega)
        rwa [show n + ((a + 1 : ℕ) : ℤ) - 2 * i = n + 1 + a - 2 * i by push_cast; ring] at this
      · intro i h1 h2
        have := H (i + 1) (by omega) (by push_cast; omega)
        rwa [show n + ((a + 1 : ℕ) : ℤ) - 2 * ((i + 1 : ℕ) : ℤ) = n - 1 + a - 2 * i by push_cast; ring, single_succ,
          show μ - (Pi.single u (i : ℤ) + Pi.single u 1) = μ - Pi.single u 1 - Pi.single u (i : ℤ) by abel] at this
    · exact exact_str_neg _ _ (by omega) _ _

/-- The leaves at `u` split into strings. -/
theorem exact_cones {u : V} {C : Cx K V} {k : ℤ} {a : ℕ} (hK : ∀ m : ℕ, 0 < m → m ≤ a → (m : K) ≠ 0) {μ}
    (H : ∀ i : ℕ, 2 * i ≤ a → (C.str (a - 2 * i) u).Exact (μ - Pi.single u (i : ℤ)) k) : (C.cones u a).Exact μ k := by
  refine exact_of_str_zero (u := u) (exact_str_cones a 0 (by omega) (fun m h1 h2 => hK m h1 (by omega)) μ ?_)
  intro i _ h2
  have := H i (by omega)
  rwa [show (0 : ℤ) + a - 2 * i = a - 2 * i by ring]

theorem str_d_single {p : ℤ} {u : V} {T : Cx K V} (t : ℕ) (m : T.M) : (T.str p u).d (Pi.single t m) =
    Pi.single t (T.d m) + Pi.single (t + 1) (if (t : ℤ) + 1 ≤ p then T.ann u m else 0) := by
  refine str_d_ext ?_ ?_ ?_
  · cases t <;> simp
  · intro j hj
    rcases lt_trichotomy (j + 1) t with h | h | h
    · simp [Pi.single_apply, show j + 1 ≠ t by omega, show j ≠ t by omega]
    · subst h; simp [Pi.single_apply]
    · by_cases h' : j = t
      · subst h'; simp [Pi.single_apply, hj]
      · simp [Pi.single_apply, show j + 1 ≠ t by omega, h']
  · intro j hj
    by_cases h : j + 1 = t
    · subst h; simp [Pi.single_apply]
    · by_cases h' : j = t
      · subst h'; simp [Pi.single_apply, hj]
      · simp [Pi.single_apply, h, h']

theorem str_mem_single {p : ℤ} {u : V} {T : Cx K V} {μ k} {t : ℕ} {m : T.M} (hm : m ∈ T.W (μ - Pi.single u (t : ℤ)) k)
    (ht : (t : ℤ) ≤ p) : (Pi.single t m : ℕ → T.M) ∈ (T.str p u).W μ k := by
  intro j
  by_cases h : j = t
  · subst h; exact ⟨by simpa using hm, fun h => by omega⟩
  · simp [Pi.single_apply, h]

/-- The complex `X` with a new vertex `u` joined to `w`. -/
abbrev hang (X : Cx K V) (u w : V) : Cx K V := (X.addVertex u).addEdge u w

section
variable {X : Cx K V} {u w : V} {p : ℤ} {μ : V → ℤ} {k : ℤ}

theorem star_support (hu : X.Free u) {z : ℕ → X.M × X.M} (hz : z ∈ ((X.addVertex u).str p u).W μ k) (j : ℕ) :
    (μ u ≠ j → (z j).1 = 0) ∧ (μ u ≠ j + 1 → (z j).2 = 0) := by
  obtain ⟨h1, h2⟩ := (hz j).1
  exact ⟨fun h => hu.W0 h1 (by simp; omega), fun h => hu.W0 h2 (by simp; omega)⟩

/-- Weight `0` at the isolated vertex `u`. -/
theorem star_zero (hu : X.Free u) (hp : 0 ≤ p) (hs : μ u = 0) (H : X.Exact μ k) :
    ((X.addVertex u).str p u).Exact μ k := by
  intro z hz dz
  have hS := star_support hu hz
  have e0 : X.d (z 0).1 = 0 := congrArg Prod.fst (str_zero_of dz)
  obtain ⟨y, hy, dy⟩ := H (z 0).1 (by simpa using (hz 0).1.1) e0
  refine ⟨Pi.single 0 (y, 0), str_mem_single ⟨by simpa using hy, Submodule.zero_mem _⟩ hp, ?_⟩
  rw [str_d_single]
  funext j
  by_cases h : j = 0
  · subst h; refine Prod.ext ?_ ?_
    · simpa [Pi.single_apply] using dy
    · simp [Pi.single_apply, (hS 0).2 (by omega)]
  · refine Prod.ext ?_ ?_
    · rw [(hS j).1 (by omega)]; simp [Pi.single_apply, h, -Prod.mk_eq_zero, ← Prod.zero_eq_mk]
    · rw [(hS j).2 (by omega)]; simp [Pi.single_apply, h, -Prod.mk_eq_zero, ← Prod.zero_eq_mk]

/-- Weights `1, …, p` at the isolated vertex `u`: no homology. -/
theorem star_mid (hu : X.Free u) {t : ℕ} (hs : μ u = t + 1) (hp : (t : ℤ) + 1 ≤ p) :
    ((X.addVertex u).str p u).Exact μ k := by
  intro z hz dz
  have hS := star_support hu hz
  have e1 : X.d (z (t + 1)).1 = -(z t).2 := by simpa using congrArg Prod.fst (str_succ_of dz hp)
  refine ⟨Pi.single t (0, (z (t + 1)).1), str_mem_single ⟨Submodule.zero_mem _, ?_⟩ (by omega), ?_⟩
  · exact mem_congr (hz (t + 1)).1.1 (by rw [single_succ]; abel) (by ring)
  · rw [str_d_single]
    funext j
    by_cases h : j = t
    · subst h; refine Prod.ext ?_ ?_
      · rw [(hS j).1 (by omega)]; simp [Pi.single_apply]
      · simp [Pi.single_apply, e1]
    · by_cases h' : j = t + 1
      · subst h'; refine Prod.ext ?_ ?_
        · simp [Pi.single_apply, hp]
        · rw [(hS _).2 (by push_cast; omega)]; simp [Pi.single_apply, hp]
      · refine Prod.ext ?_ ?_
        · rw [(hS j).1 (by omega)]; simp [Pi.single_apply, h, h']
        · rw [(hS j).2 (by omega)]; simp [Pi.single_apply, h, h']

/-- Weight `p + 1` at the isolated vertex `u`. -/
theorem star_top (hu : X.Free u) {t : ℕ} (hs : μ u = t + 1) (hp : p = t)
    (H : X.Exact (μ - Pi.single u (t : ℤ) - Pi.single u 1) (k - 1)) : ((X.addVertex u).str p u).Exact μ k := by
  intro z hz dz
  have hS := star_support hu hz
  have e : X.d (z t).2 = 0 := by
    cases t with
    | zero => simpa using congrArg Prod.snd (str_zero_of dz)
    | succ t =>
      have := congrArg Prod.snd (str_succ_of dz (j := t) (by push_cast at hp; omega))
      rw [show z t = 0 from Prod.ext ((hS t).1 (by push_cast at hs; omega)) ((hS t).2 (by push_cast at hs; omega))] at this
      simpa using this
  obtain ⟨y, hy, dy⟩ := H _ (hz t).1.2 e
  refine ⟨Pi.single t (0, -y), str_mem_single ⟨Submodule.zero_mem _, Submodule.neg_mem _ (mem_congr hy rfl (by ring))⟩
    (by omega), ?_⟩
  rw [str_d_single]
  funext j
  by_cases h : j = t
  · subst h; refine Prod.ext ?_ ?_
    · rw [(hS j).1 (by omega)]; simp [Pi.single_apply]
    · simp [Pi.single_apply, dy]
  · refine Prod.ext ?_ ?_
    · have : (z j).1 = 0 := by
        by_cases h' : μ u = j
        · rw [(hz j).2 (by omega)]; rfl
        · exact (hS j).1 h'
      rw [this]; simp [Pi.single_apply, h, hp]
    · rw [(hS j).2 (by omega)]; simp [Pi.single_apply, h, hp]

/-- The other weights at the isolated vertex `u`. -/
theorem star_out (hu : X.Free u) (hs : μ u < 0 ∨ p + 1 < μ u) : ((X.addVertex u).str p u).Exact μ k := by
  intro z hz _
  have hS := star_support hu hz
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  rw [map_zero]; symm
  funext j
  by_cases h : p < j
  · exact (hz j).2 h
  · exact Prod.ext ((hS j).1 (by omega)) ((hS j).2 (by omega))

theorem hang_support (hu : X.Free u) (hw : w ≠ u) {z : ℕ → (X.M × X.M) × (X.M × X.M)}
    (hz : z ∈ ((X.hang u w).str p u).W μ k) (j : ℕ) : (μ u ≠ j → (z j).1.1 = 0) ∧ (μ u ≠ j + 1 → (z j).1.2 = 0) ∧
      (μ u ≠ j + 1 → (z j).2.1 = 0) ∧ (μ u ≠ j + 2 → (z j).2.2 = 0) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hz j).1
  refine ⟨fun h => hu.W0 h1 ?_, fun h => hu.W0 h2 ?_, fun h => hu.W0 h3 ?_, fun h => hu.W0 h4 ?_⟩ <;>
    simp [hw, hw.symm] <;> omega

section levels
variable {M : Type*} [Zero M] (t : ℕ) (m : M)
theorem lev1 : (Pi.single (t + 1 + 1) m : ℕ → M) t = 0 := by rw [Pi.single_apply, ite_eq_right (by omega)]
theorem lev2 : (Pi.single (t + 1 + 1) m : ℕ → M) (t + 1) = 0 := by rw [Pi.single_apply, ite_eq_right (by omega)]
theorem lev3 : (Pi.single (t + 1 + 1) m : ℕ → M) (t + 2) = m := by rw [Pi.single_apply, ite_eq_left (by omega)]
theorem lev4 : (Pi.single (t + 1) m : ℕ → M) (t + 2) = 0 := by rw [Pi.single_apply, ite_eq_right (by omega)]
theorem lev5 : (Pi.single t m : ℕ → M) (t + 2) = 0 := by rw [Pi.single_apply, ite_eq_right (by omega)]
end levels

theorem quad_ext {M : Type*} {x y : (M × M) × (M × M)} (h1 : x.1.1 = y.1.1) (h2 : x.1.2 = y.1.2) (h3 : x.2.1 = y.2.1)
    (h4 : x.2.2 = y.2.2) : x = y := Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)

theorem hang_d (_ : X.Free u) (hw : w ≠ u) (a b c e : X.M) : (X.hang u w).d ((a, b), (c, e)) =
    ((X.d a, -X.d b), (-X.d c - X.ann w b, X.d e)) := by
  simp [hw, sub_eq_add_neg]

theorem hang_ann (_ : X.Free u) (_ : w ≠ u) (a b c e : X.M) : (X.hang u w).ann u ((a, b), (c, e)) =
    ((b, 0), (-e, 0)) := by
  simp

theorem hang_d' (hu : X.Free u) (hw : w ≠ u) (x : (X.M × X.M) × (X.M × X.M)) : (X.hang u w).d x =
    ((X.d x.1.1, -X.d x.1.2), (-X.d x.2.1 - X.ann w x.1.2, X.d x.2.2)) := hang_d hu hw _ _ _ _

theorem hang_ann' (hu : X.Free u) (hw : w ≠ u) (x : (X.M × X.M) × (X.M × X.M)) : (X.hang u w).ann u x =
    ((x.1.2, 0), (-x.2.2, 0)) := hang_ann hu hw _ _ _ _

/-- Weight `0` at `u`. -/
theorem hang_zero (hu : X.Free u) (hw : w ≠ u) (hp : 0 ≤ p) (hs : μ u = 0) (H : X.Exact μ k) :
    ((X.hang u w).str p u).Exact μ k := by
  intro z hz dz
  have hS := hang_support hu hw hz
  have e0 := str_zero_of dz
  rw [hang_d' hu hw] at e0
  obtain ⟨y, hy, dy⟩ := H (z 0).1.1 (by simpa using (hz 0).1.1.1) (congrArg (·.1.1) e0)
  refine ⟨Pi.single 0 ((y, 0), (0, 0)), str_mem_single ⟨⟨by simpa using hy, Submodule.zero_mem _⟩, Submodule.zero_mem _,
    Submodule.zero_mem _⟩ hp, ?_⟩
  rw [str_d_single, hang_d hu hw, hang_ann hu hw]
  funext j
  obtain ⟨h1, h2, h3, h4⟩ := hS j
  by_cases h : j = 0
  · subst h
    refine quad_ext ?_ ?_ ?_ ?_
    · simpa using dy
    · rw [h2 (by omega)]; simp
    · rw [h3 (by omega)]; simp
    · rw [h4 (by omega)]; simp
  · have : z j = 0 := quad_ext (h1 (by omega)) (h2 (by omega)) (h3 (by omega)) (h4 (by omega))
    rw [this]; simp [Pi.single_apply, h, -Prod.mk_eq_zero, ← Prod.zero_eq_mk]

/-- Weight `1` at `u`, when `u` has another leaf. -/
theorem hang_one (hu : X.Free u) (hw : w ≠ u) (hp : 1 ≤ p) (hs : μ u = 1)
    (H : X.Exact (μ - Pi.single u 1 - Pi.single w 1) (k - 1)) : ((X.hang u w).str p u).Exact μ k := by
  intro z hz dz
  have hS := hang_support hu hw hz
  have e0 := str_zero_of dz
  have e1 := str_succ_of dz (j := 0) (by simpa using hp)
  rw [hang_d' hu hw] at e0
  rw [hang_d' hu hw, hang_ann' hu hw] at e1
  have f0 : -X.d (z 0).2.1 - X.ann w (z 0).1.2 = 0 := congrArg (·.2.1) e0
  have f1 : X.d (z 1).1.1 = -(z 0).1.2 := congrArg (·.1.1) e1
  have m0 := (hz 0).1; have m1 := (hz 1).1
  have mA : (z 1).1.1 ∈ X.W (μ - Pi.single u 1) k := by simpa using m1.1.1
  have mC : (z 0).2.1 ∈ X.W (μ - Pi.single u 1 - Pi.single w 1) (k - 1) := by simpa using m0.2.1
  obtain ⟨y, hy, dy⟩ := H ((z 0).2.1 + X.ann w (z 1).1.1) (Submodule.add_mem _ mC (X.aW w mA)) (by
    rw [map_add, X.da, f1, map_neg]; linear_combination (norm := module) -f0)
  refine ⟨Pi.single 0 ((0, (z 1).1.1), (-y, 0)), str_mem_single ⟨⟨Submodule.zero_mem _, mem_congr mA (by simp) (by ring)⟩,
    Submodule.neg_mem _ (mem_congr hy (by simp) (by ring)), Submodule.zero_mem _⟩ (by simp; omega), ?_⟩
  rw [str_d_single, hang_d hu hw, hang_ann hu hw]
  funext j
  obtain ⟨h1, h2, h3, h4⟩ := hS j
  by_cases h : j = 0
  · subst h
    refine quad_ext ?_ ?_ ?_ ?_
    · rw [h1 (by omega)]; simp
    · simp [f1]
    · simp [dy]
    · rw [h4 (by omega)]; simp
  · by_cases h' : j = 1
    · subst h'
      refine quad_ext ?_ ?_ ?_ ?_
      · simp [hp]
      · rw [h2 (by push_cast; omega)]; simp [hp]
      · rw [h3 (by push_cast; omega)]; simp [hp]
      · rw [h4 (by push_cast; omega)]; simp [hp]
    · have : z j = 0 := quad_ext (h1 (by omega)) (h2 (by omega)) (h3 (by omega)) (h4 (by omega))
      rw [this]; simp [Pi.single_apply, h, h']

/-- Weight `1` at `u`, when `u` has no other leaf: `u` itself becomes a leaf of weight one at `w`. -/
theorem hang_leaf (hu : X.Free u) (hw : w ≠ u) (hp : p = 0) (hs : μ u = 1)
    (H : (X.cone w).Exact (μ - Pi.single u 1) (k - 1)) : ((X.hang u w).str p u).Exact μ k := by
  subst hp
  intro z hz dz
  have hS := hang_support hu hw hz
  have e0 := str_zero_of dz
  rw [hang_d' hu hw] at e0
  have f0 : -X.d (z 0).2.1 - X.ann w (z 0).1.2 = 0 := congrArg (·.2.1) e0
  have f1 : -X.d (z 0).1.2 = 0 := congrArg (·.1.2) e0
  have m0 := (hz 0).1
  obtain ⟨y, hy, dy⟩ := H ((z 0).1.2, (z 0).2.1) ⟨by simpa using m0.1.2, by simpa using m0.2.1⟩ (by
    refine Prod.ext (neg_eq_zero.1 f1) ?_
    change X.d (z 0).2.1 + X.ann w (z 0).1.2 = 0
    linear_combination (norm := module) -f0)
  have g1 : X.d y.1 = (z 0).1.2 := congrArg Prod.fst dy
  have g2 : X.d y.2 + X.ann w y.1 = (z 0).2.1 := congrArg Prod.snd dy
  refine ⟨Pi.single 0 ((0, -y.1), (-y.2, 0)), str_mem_single ⟨⟨Submodule.zero_mem _,
    Submodule.neg_mem _ (mem_congr hy.1 (by simp) (by ring))⟩,
    Submodule.neg_mem _ (mem_congr hy.2 (by simp) (by ring)), Submodule.zero_mem _⟩ (by simp), ?_⟩
  rw [str_d_single, hang_d hu hw]
  funext j
  obtain ⟨h1, h2, h3, h4⟩ := hS j
  by_cases h : j = 0
  · subst h
    refine quad_ext ?_ ?_ ?_ ?_
    · rw [h1 (by omega)]; simp
    · simp [g1]
    · simp [g2]
    · rw [h4 (by omega)]; simp
  · rw [(hz j).2 (by omega)]; simp [Pi.single_apply, h]

/-- Weights `2, …, p` at `u`: no homology. -/
theorem hang_mid (hu : X.Free u) (hw : w ≠ u) {t : ℕ} (hs : μ u = t + 2) (hp : (t : ℤ) + 2 ≤ p) :
    ((X.hang u w).str p u).Exact μ k := by
  intro z hz dz
  have hS := hang_support hu hw hz
  have e1 := str_succ_of dz (j := t) (by omega)
  have e2 := str_succ_of dz (j := t + 1) (by push_cast; omega)
  rw [hang_d' hu hw, hang_ann' hu hw] at e1 e2
  have f1 : -X.d (z (t + 1)).2.1 - X.ann w (z (t + 1)).1.2 = -(-(z t).2.2) := congrArg (·.2.1) e1
  have f2 : X.d (z (t + 2)).1.1 = -(z (t + 1)).1.2 := congrArg (·.1.1) e2
  have mA : (z (t + 2)).1.1 ∈ X.W (μ - Pi.single u (t : ℤ) - Pi.single u 1 - Pi.single u 1) k :=
    mem_congr (hz (t + 2)).1.1.1 (by rw [single_succ, single_succ]; abel) rfl
  have mC : (z (t + 1)).2.1 ∈ X.W (μ - Pi.single u (t : ℤ) - Pi.single u 1 - Pi.single u 1 - Pi.single w 1) (k - 1) :=
    mem_congr (hz (t + 1)).1.2.1 (by rw [single_succ]; abel) rfl
  refine ⟨Pi.single (t + 1) ((0, (z (t + 2)).1.1), (0, 0)) +
    Pi.single t ((0, 0), (0, -(z (t + 1)).2.1 - X.ann w (z (t + 2)).1.1)),
    Submodule.add_mem _ (str_mem_single ⟨⟨Submodule.zero_mem _, ?_⟩, Submodule.zero_mem _, Submodule.zero_mem _⟩
      (by push_cast; omega))
    (str_mem_single ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, Submodule.zero_mem _, Submodule.sub_mem _
      (Submodule.neg_mem _ ?_) ?_⟩ (by omega)), ?_⟩
  · exact mem_congr mA (by rw [single_succ]; abel) (by ring)
  · exact mem_congr mC (by abel) (by ring)
  · exact mem_congr (X.aW w mA) (by abel) (by ring)
  rw [map_add, str_d_single, str_d_single, hang_d hu hw, hang_d hu hw, hang_ann hu hw, hang_ann hu hw]
  funext j
  obtain ⟨h1, h2, h3, h4⟩ := hS j
  by_cases h : j = t
  · subst h
    refine quad_ext ?_ ?_ ?_ ?_
    · rw [h1 (by omega)]; simp [lev1, lev2, lev3, lev4, lev5]
    · rw [h2 (by omega)]; simp [lev1, lev2, lev3, lev4, lev5]
    · rw [h3 (by omega)]; simp [lev1, lev2, lev3, lev4, lev5]
    · simp [lev1, lev2, lev3, lev4, lev5, X.da, f2]; linear_combination (norm := module) f1
  · by_cases h' : j = t + 1
    · subst h'
      refine quad_ext ?_ ?_ ?_ ?_
      · rw [h1 (by push_cast; omega)]; simp [lev1, lev2, lev3, lev4, lev5, show (t : ℤ) + 1 ≤ p by omega]
      · simp [lev1, lev2, lev3, lev4, lev5, f2, show (t : ℤ) + 1 ≤ p by omega]
      · simp [lev1, lev2, lev3, lev4, lev5, show (t : ℤ) + 1 ≤ p by omega]
      · rw [h4 (by push_cast; omega)]; simp [lev1, lev2, lev3, lev4, lev5, show (t : ℤ) + 1 ≤ p by omega]
    · by_cases h'' : j = t + 2
      · subst h''
        refine quad_ext ?_ ?_ ?_ ?_
        · simp [lev1, lev2, lev3, lev4, lev5, show (t : ℤ) + 1 + 1 ≤ p by omega]
        · rw [h2 (by push_cast; omega)]; simp [lev1, lev2, lev3, lev4, lev5, show (t : ℤ) + 1 + 1 ≤ p by omega]
        · rw [h3 (by push_cast; omega)]; simp [lev1, lev2, lev3, lev4, lev5, show (t : ℤ) + 1 + 1 ≤ p by omega]
        · rw [h4 (by push_cast; omega)]; simp [lev1, lev2, lev3, lev4, lev5, show (t : ℤ) + 1 + 1 ≤ p by omega]
      · have : z j = 0 := quad_ext (h1 (by omega)) (h2 (by omega)) (h3 (by omega)) (h4 (by omega))
        rw [this]; simp [Pi.single_apply, h, h', h'']

/-- Weight `p + 1` at `u`, when `u` has another leaf. -/
theorem hang_top (hu : X.Free u) (hw : w ≠ u) {t : ℕ} (hs : μ u = t + 2) (hp : p = t + 1)
    (H : X.Exact (μ - Pi.single u (t : ℤ) - Pi.single u 1 - Pi.single u 1) (k - 1)) :
    ((X.hang u w).str p u).Exact μ k := by
  intro z hz dz
  have hS := hang_support hu hw hz
  have e1 := str_succ_of dz (j := t) (by omega)
  rw [hang_d' hu hw, hang_ann' hu hw] at e1
  have f1 : -X.d (z (t + 1)).2.1 - X.ann w (z (t + 1)).1.2 = -(-(z t).2.2) := congrArg (·.2.1) e1
  have f2 : -X.d (z (t + 1)).1.2 = 0 := by
    have := congrArg (·.1.2) e1; simpa using this
  have mC : (z (t + 1)).2.1 ∈ X.W (μ - Pi.single u (t : ℤ) - Pi.single u 1 - Pi.single u 1 - Pi.single w 1) (k - 1) :=
    mem_congr (hz (t + 1)).1.2.1 (by rw [single_succ]; abel) rfl
  obtain ⟨y, hy, dy⟩ := H (z (t + 1)).1.2 (mem_congr (hz (t + 1)).1.1.2 (by rw [single_succ]; abel) rfl) (neg_eq_zero.1 f2)
  refine ⟨Pi.single (t + 1) ((0, -y), (0, 0)) + Pi.single t ((0, 0), (0, X.ann w y - (z (t + 1)).2.1)),
    Submodule.add_mem _ (str_mem_single ⟨⟨Submodule.zero_mem _, Submodule.neg_mem _ ?_⟩, Submodule.zero_mem _,
      Submodule.zero_mem _⟩ (by push_cast; omega))
    (str_mem_single ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, Submodule.zero_mem _, Submodule.sub_mem _
      ?_ ?_⟩ (by omega)), ?_⟩
  · exact mem_congr hy (by rw [single_succ]; abel) (by ring)
  · exact mem_congr (X.aW w hy) (by abel) (by ring)
  · exact mem_congr mC (by abel) (by ring)
  rw [map_add, str_d_single, str_d_single, hang_d hu hw, hang_d hu hw, hang_ann hu hw, hang_ann hu hw]
  funext j
  obtain ⟨h1, h2, h3, h4⟩ := hS j
  by_cases h : j = t
  · subst h
    refine quad_ext ?_ ?_ ?_ ?_
    · rw [h1 (by omega)]; simp [lev1, lev2, lev3, lev4, lev5]
    · rw [h2 (by omega)]; simp [lev1, lev2, lev3, lev4, lev5]
    · rw [h3 (by omega)]; simp [lev1, lev2, lev3, lev4, lev5]
    · simp [lev1, lev2, lev3, lev4, lev5, X.da, dy]; linear_combination (norm := module) f1
  · by_cases h' : j = t + 1
    · subst h'
      refine quad_ext ?_ ?_ ?_ ?_
      · rw [h1 (by push_cast; omega)]; simp [lev1, lev2, lev3, lev4, lev5, show (t : ℤ) + 1 ≤ p by omega]
      · simp [lev1, lev2, lev3, lev4, lev5, dy, show (t : ℤ) + 1 ≤ p by omega]
      · simp [lev1, lev2, lev3, lev4, lev5, show (t : ℤ) + 1 ≤ p by omega]
      · rw [h4 (by push_cast; omega)]; simp [lev1, lev2, lev3, lev4, lev5, show (t : ℤ) + 1 ≤ p by omega]
    · by_cases h'' : j = t + 2
      · subst h''
        rw [(hz (t + 2)).2 (by push_cast; omega)]
        simp [Pi.single_apply, show ¬ (t : ℤ) + 1 + 1 ≤ p by omega]
      · have : z j = 0 := quad_ext (h1 (by omega)) (h2 (by omega)) (h3 (by omega)) (h4 (by omega))
        rw [this]; simp [Pi.single_apply, h, h', h'']

/-- Weight `p + 2` at `u`. -/
theorem hang_top' (hu : X.Free u) (hw : w ≠ u) {t : ℕ} (hs : μ u = t + 2) (hp : p = t)
    (H : X.Exact (μ - Pi.single u (t : ℤ) - Pi.single u 1 - Pi.single u 1 - Pi.single w 1) (k - 1 - 1)) :
    ((X.hang u w).str p u).Exact μ k := by
  intro z hz dz
  have hS := hang_support hu hw hz
  have f1 : X.d (z t).2.2 = 0 := by
    cases t with
    | zero => have := str_zero_of dz; rw [hang_d' hu hw] at this; exact congrArg (·.2.2) this
    | succ t =>
      have := str_succ_of dz (j := t) (by push_cast at hp; omega)
      rw [hang_d' hu hw, hang_ann' hu hw] at this
      simpa using congrArg (·.2.2) this
  obtain ⟨y, hy, dy⟩ := H (z t).2.2 (mem_congr (hz t).1.2.2 (by abel) rfl) f1
  refine ⟨Pi.single t ((0, 0), (0, y)), str_mem_single ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, Submodule.zero_mem _,
    mem_congr hy (by abel) (by ring)⟩ (by omega), ?_⟩
  rw [str_d_single, hang_d hu hw]
  funext j
  obtain ⟨h1, h2, h3, h4⟩ := hS j
  by_cases h : j = t
  · subst h
    refine quad_ext ?_ ?_ ?_ ?_
    · rw [h1 (by omega)]; simp
    · rw [h2 (by omega)]; simp
    · rw [h3 (by omega)]; simp
    · simp [dy]
  · have : z j = 0 := by
      by_cases h' : p < j
      · exact (hz j).2 h'
      · exact quad_ext (h1 (by omega)) (h2 (by omega)) (h3 (by omega)) (h4 (by omega))
    rw [this]; simp [Pi.single_apply, h, show ¬ (t : ℤ) + 1 ≤ p by omega]

/-- The other weights at `u`. -/
theorem hang_out (hu : X.Free u) (hw : w ≠ u) (hs : μ u < 0 ∨ p + 2 < μ u) : ((X.hang u w).str p u).Exact μ k := by
  intro z hz _
  have hS := hang_support hu hw hz
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  rw [map_zero]; symm
  funext j
  obtain ⟨h1, h2, h3, h4⟩ := hS j
  by_cases h : p < j
  · exact (hz j).2 h
  · exact quad_ext (h1 (by omega)) (h2 (by omega)) (h3 (by omega)) (h4 (by omega))
end

/-! ### The homology of a new vertex with leaves -/

section
variable {X : Cx K V} {u w : V} {a : ℕ} {μ ν : V → ℤ} {κ : ℤ}

theorem At.exact {C : Cx K V} {μ ν : V → ℤ} {κ k l : ℤ} (h : C.At μ κ) (hk : k ≠ κ) (e : ν = μ) (e' : l = k) :
    C.Exact ν l := by
  subst e e'; exact h _ hk

/-- An isolated vertex with `a` leaves. -/
theorem star_at (hK : ∀ m : ℕ, 0 < m → m ≤ a → (m : K) ≠ 0) (hu : X.Free u) (H : X.At (μ - Pi.single u (μ u)) κ) :
    ((X.addVertex u).cones u a).At μ (if 2 * μ u ≤ a then κ else κ + 1) := by
  intro k hk
  refine exact_cones hK fun i hi => ?_
  have hs : (μ - Pi.single u (i : ℤ) : V → ℤ) u = μ u - i := by simp
  by_cases h0 : μ u - i < 0 ∨ (a : ℤ) - 2 * i + 1 < μ u - i
  · exact star_out hu (by rw [hs]; exact h0)
  by_cases h1 : μ u - i = 0
  · rw [ite_eq_left (by omega)] at hk
    exact star_zero hu (by omega) (by rw [hs]; exact h1) (H.exact hk (by rw [show μ u = i by omega]) rfl)
  by_cases h2 : μ u - i = (a : ℤ) - 2 * i + 1
  · rw [ite_eq_right (by omega)] at hk
    refine star_top hu (t := a - 2 * i) (by rw [hs]; omega) (by omega) (H.exact (k := k - 1) (by omega) ?_ rfl)
    rw [sub_sub, sub_sub, ← Pi.single_add, ← Pi.single_add]; congr 2; omega
  · exact star_mid hu (t := (μ u - i - 1).toNat) (by rw [hs]; omega) (by omega)

/-- Small weight at `u`. -/
theorem hang_at_low (hK : ∀ m : ℕ, 0 < m → m ≤ a → (m : K) ≠ 0) (hu : X.Free u) (hw : w ≠ u) (hs : 2 * μ u ≤ a + 1)
    (hν : ν = μ - Pi.single u (μ u)) (H0 : X.At ν κ) (H1 : X.At (ν - Pi.single w 1) (κ - 1)) :
    ((X.hang u w).cones u a).At μ κ := by
  subst hν
  intro k hk
  refine exact_cones hK fun i hi => ?_
  have hs' : (μ - Pi.single u (i : ℤ) : V → ℤ) u = μ u - i := by simp
  by_cases h0 : μ u - i < 0
  · exact hang_out hu hw (by rw [hs']; exact Or.inl h0)
  by_cases h1 : μ u - i = 0
  · exact hang_zero hu hw (by omega) (by rw [hs']; exact h1) (H0.exact hk (by rw [show μ u = i by omega]) rfl)
  by_cases h2 : μ u - i = 1
  · refine hang_one hu hw (by omega) (by rw [hs']; exact h2) (H1.exact (k := k - 1) (by omega) ?_ rfl)
    rw [sub_sub μ, ← Pi.single_add]; congr 3; omega
  · exact hang_mid hu hw (t := (μ u - i - 2).toNat) (by rw [hs']; omega) (by omega)

/-- Middle weight at `u`. -/
theorem hang_at_mid (hK : ∀ m : ℕ, 0 < m → m ≤ a → (m : K) ≠ 0) (hu : X.Free u) (hw : w ≠ u) (hs : 2 * μ u = a + 2)
    (hν : ν = μ - Pi.single u (μ u)) (H : (X.cone w).At ν κ) : ((X.hang u w).cones u a).At μ (κ + 1) := by
  subst hν
  intro k hk
  refine exact_cones hK fun i hi => ?_
  have hs' : (μ - Pi.single u (i : ℤ) : V → ℤ) u = μ u - i := by simp
  by_cases h2 : μ u - i = 1
  · refine hang_leaf hu hw (by omega) (by rw [hs']; exact h2) (H.exact (k := k - 1) (by omega) ?_ rfl)
    rw [sub_sub μ, ← Pi.single_add]; congr 2; omega
  · exact hang_mid hu hw (t := (μ u - i - 2).toNat) (by rw [hs']; omega) (by omega)

/-- Large weight at `u`. -/
theorem hang_at_high (hK : ∀ m : ℕ, 0 < m → m ≤ a → (m : K) ≠ 0) (hu : X.Free u) (hw : w ≠ u) (hs : a + 3 ≤ 2 * μ u)
    (hν : ν = μ - Pi.single u (μ u)) (H0 : X.At ν κ) (H1 : X.At (ν - Pi.single w 1) (κ - 1)) :
    ((X.hang u w).cones u a).At μ (κ + 1) := by
  subst hν
  intro k hk
  refine exact_cones hK fun i hi => ?_
  have hs' : (μ - Pi.single u (i : ℤ) : V → ℤ) u = μ u - i := by simp
  by_cases h0 : (a : ℤ) - 2 * i + 2 < μ u - i
  · exact hang_out hu hw (by rw [hs']; exact Or.inr h0)
  by_cases h1 : μ u - i = (a : ℤ) - 2 * i + 2
  · refine hang_top' hu hw (t := a - 2 * i) (by rw [hs']; omega) (by omega) (H1.exact (k := k - 1 - 1) (by omega) ?_ rfl)
    rw [sub_sub μ, sub_sub μ, sub_sub μ, ← Pi.single_add, ← Pi.single_add, ← Pi.single_add]; congr 3; omega
  by_cases h2 : μ u - i = (a : ℤ) - 2 * i + 1
  · refine hang_top hu hw (t := a - 2 * i - 1) (by rw [hs']; omega) (by omega) (H0.exact (k := k - 1) (by omega) ?_ rfl)
    rw [sub_sub μ, sub_sub μ, sub_sub μ, ← Pi.single_add, ← Pi.single_add, ← Pi.single_add]; congr 2; omega
  · exact hang_mid hu hw (t := (μ u - i - 2).toNat) (by rw [hs']; omega) (by omega)

/-- Two consecutive weights at `w` have homology in consecutive degrees. -/
def Two (X : Cx K V) (w : V) : Prop := ∀ ν, ∃ κ, X.At ν κ ∧ X.At (ν - Pi.single w 1) (κ - 1)

theorem gran_star (hK : ∀ m : ℕ, 0 < m → m ≤ a → (m : K) ≠ 0) (hu : X.Free u) (H : X.Gran) :
    ((X.addVertex u).cones u a).Gran := fun μ =>
  let ⟨_, h⟩ := H (μ - Pi.single u (μ u)); ⟨_, star_at hK hu h⟩

theorem gran_hang (hK : ∀ m : ℕ, 0 < m → m ≤ a → (m : K) ≠ 0) (hu : X.Free u) (hw : w ≠ u) (H : X.Two w)
    (H' : (X.cone w).Gran) : ((X.hang u w).cones u a).Gran := by
  intro μ
  obtain ⟨κ, h0, h1⟩ := H (μ - Pi.single u (μ u))
  rcases lt_trichotomy (2 * μ u) (a + 2) with h | h | h
  · exact ⟨_, hang_at_low hK hu hw (by omega) rfl h0 h1⟩
  · obtain ⟨κ', h'⟩ := H' (μ - Pi.single u (μ u))
    exact ⟨_, hang_at_mid hK hu hw h rfl h'⟩
  · exact ⟨_, hang_at_high hK hu hw (by omega) rfl h0 h1⟩

/-- A new leaf attached to `w`. -/
theorem gran_leaf (hu : X.Free u) (hw : w ≠ u) (H : X.Gran) (H' : (X.cone w).Gran) : (X.hang u w).Gran := by
  intro μ
  obtain ⟨κ, h⟩ := H (μ - Pi.single u (μ u))
  obtain ⟨κ1, h1⟩ := H (μ - Pi.single u (μ u) - Pi.single w 1)
  obtain ⟨κ', h'⟩ := H' (μ - Pi.single u (μ u))
  by_cases e0 : μ u = 0
  · exact ⟨κ, fun k hk => exact_of_str_zero (u := u) (hang_zero hu hw le_rfl e0 (h.exact hk (by simp [e0]) rfl))⟩
  by_cases e1 : μ u = 1
  · exact ⟨κ' + 1, fun k hk => exact_of_str_zero (u := u) (hang_leaf hu hw rfl e1
      (h'.exact (k := k - 1) (by omega) (by rw [e1]) rfl))⟩
  by_cases e2 : μ u = 2
  · refine ⟨κ1 + 2, fun k hk => exact_of_str_zero (u := u) (hang_top' hu hw (t := 0) (by simpa using e2) (by simp)
      (h1.exact (k := k - 1 - 1) (by omega) ?_ rfl))⟩
    rw [e2, sub_sub μ, sub_sub μ, ← Pi.single_add, ← Pi.single_add]; rfl
  · exact ⟨0, fun k _ => exact_of_str_zero (u := u) (hang_out hu hw (by omega))⟩

/-- A new path of two vertices attached to `w`, the last one of weight one. -/
theorem gran_leg (hu : X.Free u) (hw : w ≠ u) (H : X.Gran) : ((X.hang u w).cone u).Gran := by
  have hK : ∀ m : ℕ, 0 < m → m ≤ 1 → (m : K) ≠ 0 := fun m h1 h2 => by
    obtain rfl : m = 1 := by omega
    simp
  intro μ
  obtain ⟨κ, h⟩ := H (μ - Pi.single u (μ u))
  obtain ⟨κ1, h1⟩ := H (μ - Pi.single u (μ u) - Pi.single w 1)
  have key : ∀ k, ((X.hang u w).str 1 u).Exact μ k → ((X.hang u w).cone u).Exact μ k := by
    intro k hk
    refine exact_cones (a := 1) hK fun i hi => ?_
    obtain rfl : i = 0 := by omega
    rw [show ((1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) = 1 by norm_num, show μ - Pi.single u ((0 : ℕ) : ℤ) = μ by simp]
    exact hk
  by_cases e0 : μ u = 0
  · exact ⟨κ, fun k hk => key k (hang_zero hu hw (by omega) e0 (h.exact hk (by simp [e0]) rfl))⟩
  by_cases e1 : μ u = 1
  · exact ⟨κ1 + 1, fun k hk => key k (hang_one hu hw le_rfl e1 (h1.exact (k := k - 1) (by omega) (by rw [e1]) rfl))⟩
  by_cases e2 : μ u = 2
  · refine ⟨κ + 1, fun k hk => key k (hang_top hu hw (t := 0) (by simpa using e2) (by simp)
      (h.exact (k := k - 1) (by omega) ?_ rfl))⟩
    rw [e2, sub_sub μ, sub_sub μ, ← Pi.single_add, ← Pi.single_add]; rfl
  by_cases e3 : μ u = 3
  · refine ⟨κ1 + 2, fun k hk => key k (hang_top' hu hw (t := 1) (by simpa using e3) (by simp)
      (h1.exact (k := k - 1 - 1) (by omega) ?_ rfl))⟩
    rw [e3, sub_sub μ, sub_sub μ, ← Pi.single_add, ← Pi.single_add]; rfl
  · exact ⟨0, fun k _ => key k (hang_out hu hw (by omega))⟩
end

end Cx
end Granular
