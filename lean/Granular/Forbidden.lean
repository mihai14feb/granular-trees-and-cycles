import Granular.Forbidden1
import Granular.Forbidden2
import Granular.Forbidden3
import Granular.SearchData

/-!
# The forbidden graphs are not granular

This file was written by `checks/lean_gen/gen_bad2.py`.
-/

namespace Granular

set_option maxRecDepth 100000 in
theorem bad_forbidden : (bad1 ++ (bad2 ++ bad3)).map (fun b => (b.n, b.m)) = forbidden := by decide +kernel

/-- **The 86 forbidden graphs are not granular.** -/
theorem forbidden_not_gran (K : Type*) [Field K] [CharZero K] : ∀ q ∈ forbidden, ¬ Gr K (gph q.1 q.2) := by
  intro q hq
  rw [← bad_forbidden] at hq
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
  refine b.sound ?_
  simp only [List.mem_append] at hb
  rcases hb with h | h | h
  exacts [List.all_eq_true.1 bad1_ok b h, List.all_eq_true.1 bad2_ok b h, List.all_eq_true.1 bad3_ok b h]

end Granular
