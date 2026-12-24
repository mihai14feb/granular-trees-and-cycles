import Granular.Cycle
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# The cycle graph

The listing of the cycle graph on `Fin (n + 3)` that starts at a given vertex, and the theorem on cycles.
-/

namespace Granular
universe u v
variable {K : Type u} [Field K]
namespace Cx
open SimpleGraph Fin.CommRing

theorem pathE_map {V : Type v} (f : ℕ → V) : ∀ k s : ℕ,
    pathE (f s) ((List.range' (s + 1) k).map f) (f (s + k + 1)) = (List.range' s (k + 1)).map fun i => (f i, f (i + 1))
  | 0, s => by simp [pathE]
  | k + 1, s => by
    rw [List.range'_succ, List.map_cons, pathE, List.range'_succ, List.map_cons]
    rw [show s + (k + 1) + 1 = (s + 1) + k + 1 by ring, pathE_map f k (s + 1)]

section
variable {n : ℕ}

theorem cast_inj {i j : ℕ} (hi : i < n + 3) (hj : j < n + 3) (h : (i : Fin (n + 3)) = j) : i = j := by
  have := congrArg Fin.val h
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

theorem two_ne : (1 : Fin (n + 3)) + 1 ≠ 0 := fun h => by
  have := cast_inj (n := n) (i := 2) (j := 0) (by omega) (by omega) (by push_cast; rw [← h]; norm_num)
  omega

/-- The vertex number `i` after `r`. -/
def vtx (r : Fin (n + 3)) (i : ℕ) : Fin (n + 3) := r + i

theorem vtx_succ (r : Fin (n + 3)) (i : ℕ) : vtx r (i + 1) = vtx r i + 1 := by simp [vtx, add_assoc]
theorem vtx_zero (r : Fin (n + 3)) : vtx r 0 = r := by simp [vtx]
theorem vtx_last (r : Fin (n + 3)) : vtx r (n + 3) = r := by simp [vtx]
theorem vtx_inj (r : Fin (n + 3)) {i j : ℕ} (hi : i < n + 3) (hj : j < n + 3) (h : vtx r i = vtx r j) : i = j :=
  cast_inj hi hj (add_left_cancel h)
theorem vtx_surj (r x : Fin (n + 3)) : ∃ i < n + 3, vtx r i = x := ⟨(x - r).val, (x - r).isLt, by simp [vtx]⟩

/-- The vertices after `r`. -/
def rest (r : Fin (n + 3)) : List (Fin (n + 3)) := (List.range' 1 (n + 2)).map (vtx r)

theorem cons_rest (r : Fin (n + 3)) : r :: rest r = (List.range' 0 (n + 3)).map (vtx r) := by
  conv_rhs => rw [List.range'_succ, List.map_cons, vtx_zero]
  rfl

theorem edges_rest (r : Fin (n + 3)) : pathE r (rest r) r = (List.range' 0 (n + 3)).map fun i => (vtx r i, vtx r i + 1) := by
  have := pathE_map (vtx r) (n + 2) 0
  rw [vtx_zero, show 0 + (n + 2) + 1 = n + 3 by ring, vtx_last] at this
  simp only [vtx_succ] at this
  exact this

theorem nodup_rest (r : Fin (n + 3)) : (r :: rest r).Nodup := by
  rw [cons_rest]
  refine List.Nodup.map_on (fun i hi j hj h => vtx_inj r ?_ ?_ h) List.nodup_range'
  · simpa using hi
  · simpa using hj

theorem mem_rest (r x : Fin (n + 3)) : x ∈ r :: rest r := by
  rw [cons_rest]
  obtain ⟨i, hi, h⟩ := vtx_surj r x
  exact List.mem_map.2 ⟨i, by simpa using hi, h⟩

/-- The complex of the cycle graph is the complex of the cycle listed from `r`. -/
theorem cycle_eqv (r : Fin (n + 3)) : Eqv (gcx K (cycleGraph (n + 3)) Finset.univ)
    (gr ((pt : Cx K (Fin (n + 3))).addVertex r) (rest r) (pathE r (rest r) r)) := by
  rw [← gr_append]
  refine (gcx_eqv (nodup_rest r) (by intro x; simpa using mem_rest r x) ?_ ?_).trans
    (gr_perm_vertices (List.perm_append_singleton r _).symm (nodup_rest r) _)
  · rw [edges_rest, List.map_map]
    refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range'
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, h'⟩
    · exact vtx_inj r (by simpa using hi) (by simpa using hj) h
    · simp only at h h'
      rw [h, add_assoc] at h'
      exact (two_ne (by simpa using h')).elim
  · intro e
    induction e with | _ x y =>
    rw [edges_rest, List.map_map, List.mem_map, SimpleGraph.mem_edgeSet, cycleGraph_adj (n := n + 1)]
    constructor
    · rintro ⟨i, -, h⟩
      refine ⟨?_, by simp⟩
      rcases Sym2.eq_iff.1 h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp only at h h' <;> subst h h'
      · right; exact add_sub_cancel_left _ _
      · left; exact add_sub_cancel_left _ _
    · rintro ⟨h | h, -⟩
      · obtain ⟨i, hi, hi'⟩ := vtx_surj r y
        exact ⟨i, by simpa using hi, by simp only [Function.comp, hi']; rw [Sym2.eq_swap, ← h, add_sub_cancel]⟩
      · obtain ⟨i, hi, hi'⟩ := vtx_surj r x
        exact ⟨i, by simpa using hi, by simp only [Function.comp, hi']; rw [← h, add_sub_cancel]⟩

/-- If all weights are `1` or `2`, the homology of the cycle graph lives in degree `N - ⌊(N + 1) / 3⌋`, where `N` is
the sum of the weights. -/
theorem cycle_at {μ : Fin (n + 3) → ℤ} (h : ∀ i, μ i = 1 ∨ μ i = 2) :
    (gcx K (cycleGraph (n + 3)) Finset.univ).At μ (cdeg (∑ i, μ i)) := by
  intro k hk
  rw [(cycle_eqv 0).exact_iff]
  refine arc_at _ _ μ rfl (nodup_rest 0) (fun x _ => h x) k ?_
  have : (((0 : Fin (n + 3)) :: rest 0).map μ).sum = ∑ i, μ i := by
    rw [← Finset.sum_map_toList]
    refine List.Perm.sum_eq (List.Perm.map _ ((List.perm_ext_iff_of_nodup (nodup_rest 0) (Finset.nodup_toList _)).2 ?_))
    intro x; simpa using mem_rest 0 x
  rwa [this]

/-- **Cycles are granular**, over every field. -/
theorem cycle_gran : (gcx K (cycleGraph (n + 3)) Finset.univ).Gran := by
  intro μ
  by_cases h : ∀ i, μ i = 1 ∨ μ i = 2
  · exact ⟨_, cycle_at h⟩
  · push Not at h
    obtain ⟨p, h1, h2⟩ := h
    rw [(cycle_eqv (p - 1)).conc_iff]
    have e : rest (p - 1) = p :: (List.range' 2 (n + 1)).map (vtx (p - 1)) := by
      rw [rest, List.range'_succ, List.map_cons, show vtx (p - 1) 1 = p by simp [vtx]]
    have := nodup_rest (p - 1)
    rw [e] at this ⊢
    exact arc_conc this h1 h2

end
end Cx
end Granular
