import Granular.DoubleStar

/-!
# An isolated vertex with two leaves

Over a field of characteristic two the splitting into strings is not available for two leaves. The result is still
true, by direct elimination. This is what makes the theorem on cycles independent of the characteristic.
-/

set_option linter.unusedSimpArgs false

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]
namespace Cx

theorem gran_star_two {X : Cx K V} {w : V} (hw : X.Free w) (H : X.Gran) : ((X.addVertex w).cones w 2).Gran := by
  intro μ
  obtain ⟨κ, h⟩ := H (μ - Pi.single w (μ w))
  have hW : ∀ (j : ℤ), μ w = j → ∀ {k l : ℤ}, k = l → l ≠ κ → X.Exact (μ - Pi.single w j) k := by
    intro j hj k l e e'; rw [← hj, e]; exact h l e'
  refine ⟨if μ w ≤ 1 then κ else κ + 1, fun k hk => ?_⟩
  change (((X.addVertex w).cone w).cone w).Exact μ k
  rintro ⟨⟨⟨a0, b0⟩, a1, b1⟩, ⟨a2, b2⟩, a3, b3⟩ hz dz
  simp only [Submodule.mem_prod] at hz
  obtain ⟨⟨⟨ha0, hb0⟩, ha1, hb1⟩, ⟨ha2, hb2⟩, ha3, hb3⟩ := hz
  have z0 : ∀ {j : ℤ} {ν : V → ℤ} {l : ℤ} {m : X.M}, m ∈ X.W ν l → ν w = μ w - j → μ w ≠ j → m = 0 :=
    fun hm e hj => hw.W0 hm (by rw [e]; omega)
  simp at dz
  obtain ⟨⟨⟨e1, e2⟩, e3, e4⟩, ⟨e5, e6⟩, e7, e8⟩ := dz
  by_cases r0 : μ w = 0
  · obtain rfl := z0 (j := 1) hb0 (by simp) (by omega)
    obtain rfl := z0 (j := 1) ha1 (by simp) (by omega)
    obtain rfl := z0 (j := 2) hb1 (by simp; ring) (by omega)
    obtain rfl := z0 (j := 1) ha2 (by simp) (by omega)
    obtain rfl := z0 (j := 2) hb2 (by simp; ring) (by omega)
    obtain rfl := z0 (j := 2) ha3 (by simp; ring) (by omega)
    obtain rfl := z0 (j := 3) hb3 (by simp; ring) (by omega)
    obtain ⟨y, hy, dy⟩ := hW 0 r0 (k := k) rfl (by simpa [r0] using hk) a0 (by simpa using ha0) e1
    refine ⟨(((y, 0), (0, 0)), ((0, 0), (0, 0))), ?_, by simp [dy]⟩
    simp only [Submodule.mem_prod, Submodule.zero_mem, and_true]
    simpa using hy
  by_cases r1 : μ w = 1
  · obtain rfl := z0 (j := 0) ha0 (by simp) (by omega)
    obtain rfl := z0 (j := 2) hb1 (by simp; ring) (by omega)
    obtain rfl := z0 (j := 2) hb2 (by simp; ring) (by omega)
    obtain rfl := z0 (j := 2) ha3 (by simp; ring) (by omega)
    obtain rfl := z0 (j := 3) hb3 (by simp; ring) (by omega)
    obtain ⟨y, hy, dy⟩ := hW 1 r1 (k := k) rfl (by simpa [r1] using hk) (a1 - a2) (Submodule.sub_mem _ ha1 ha2) (by
      rw [map_sub]; linear_combination (norm := module) e3 - e5)
    refine ⟨(((0, a2), (y, 0)), ((0, 0), (0, 0))), ?_, ?_⟩
    · simp only [Submodule.mem_prod, Submodule.zero_mem, and_true, true_and]
      exact ⟨mem_congr ha2 rfl (by ring), hy⟩
    · simp [dy]; linear_combination (norm := module) -e5
  by_cases r2 : μ w = 2
  · obtain rfl := z0 (j := 0) ha0 (by simp) (by omega)
    obtain rfl := z0 (j := 1) hb0 (by simp) (by omega)
    obtain rfl := z0 (j := 1) ha1 (by simp) (by omega)
    obtain rfl := z0 (j := 1) ha2 (by simp) (by omega)
    obtain rfl := z0 (j := 3) hb3 (by simp; ring) (by omega)
    have e4' : X.d b1 = 0 := by simpa using e4
    have hm : ∀ {l}, μ - Pi.single w 1 - Pi.single w 1 = μ - Pi.single w 2 ∧ l = l := fun {l : ℤ} =>
      ⟨by rw [sub_sub, ← Pi.single_add]; rfl, rfl⟩
    obtain ⟨y, hy, dy⟩ := hW 2 r2 (k := k - 1) (l := k - 1) rfl (by simp [r2] at hk; omega) b1
      (mem_congr hb1 (hm (l := k)).1 rfl) e4'
    refine ⟨(((0, 0), (0, -y)), ((0, a3 + y), (0, 0))), ?_, ?_⟩
    · simp only [Submodule.mem_prod, Submodule.zero_mem, and_true, true_and]
      exact ⟨Submodule.neg_mem _ (mem_congr hy (hm (l := k)).1.symm (by ring)), Submodule.add_mem _ (mem_congr ha3 rfl (by ring))
        (mem_congr hy (hm (l := k)).1.symm (by ring))⟩
    · simp [dy]; linear_combination (norm := module) -e7
  by_cases r3 : μ w = 3
  · obtain rfl := z0 (j := 0) ha0 (by simp) (by omega)
    obtain rfl := z0 (j := 1) hb0 (by simp) (by omega)
    obtain rfl := z0 (j := 1) ha1 (by simp) (by omega)
    obtain rfl := z0 (j := 2) hb1 (by simp; ring) (by omega)
    obtain rfl := z0 (j := 1) ha2 (by simp) (by omega)
    obtain rfl := z0 (j := 2) hb2 (by simp; ring) (by omega)
    obtain rfl := z0 (j := 2) ha3 (by simp; ring) (by omega)
    have e8' : X.d b3 = 0 := by simpa using e8
    have hm : μ - Pi.single w 1 - Pi.single w 1 - Pi.single w 1 = μ - Pi.single w 3 := by
      rw [sub_sub, sub_sub, ← Pi.single_add, ← Pi.single_add]; rfl
    obtain ⟨y, hy, dy⟩ := hW 3 r3 (k := k - 1) (l := k - 1) rfl (by simp [r3] at hk; omega) b3
      (mem_congr hb3 hm rfl) e8'
    refine ⟨(((0, 0), (0, 0)), ((0, 0), (0, -y))), ?_, by simp [dy]⟩
    simp only [Submodule.mem_prod, Submodule.zero_mem, and_true, true_and]
    exact Submodule.neg_mem _ (mem_congr hy hm.symm (by ring))
  · obtain rfl := z0 (j := 0) ha0 (by simp) (by omega)
    obtain rfl := z0 (j := 1) hb0 (by simp) (by omega)
    obtain rfl := z0 (j := 1) ha1 (by simp) (by omega)
    obtain rfl := z0 (j := 2) hb1 (by simp; ring) (by omega)
    obtain rfl := z0 (j := 1) ha2 (by simp) (by omega)
    obtain rfl := z0 (j := 2) hb2 (by simp; ring) (by omega)
    obtain rfl := z0 (j := 2) ha3 (by simp; ring) (by omega)
    obtain rfl := z0 (j := 3) hb3 (by simp; ring) (by omega)
    exact ⟨0, Submodule.zero_mem _, by rw [map_zero]; rfl⟩

/-- An isolated vertex with any number of leaves. Only for three or more leaves the characteristic matters. -/
theorem gran_star_any {X : Cx K V} {u : V} {a : ℕ} (hK : 3 ≤ a → ∀ m : ℕ, 0 < m → m ≤ a → (m : K) ≠ 0) (hu : X.Free u)
    (H : X.Gran) : ((X.addVertex u).cones u a).Gran := by
  rcases Nat.lt_or_ge a 2 with h | h
  · refine gran_star (fun m h1 h2 => ?_) hu H
    obtain rfl : m = 1 := by omega
    simp
  rcases h.eq_or_lt with h | h
  · rw [← h]; exact gran_star_two hu H
  · exact gran_star (hK h) hu H

end Cx
end Granular
