import Granular.ListData

/-!
# The families are the graphs that can be reduced to the 39 graphs

`good_iff_fams` compares the families `fams`, which stand for the items 2 to 11 of Theorem 16, with the inductive predicate `Good`.
-/

namespace Granular
universe v

set_option maxRecDepth 100000 in
theorem fams_check : fams.all Fam.check = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pats_check : patCheck fams pats baseCerts = true := by decide +kernel

/-- The graphs that can be reduced to one of the graphs in `baseGraphs` are the graphs of the families. -/
theorem good_iff_fams {V : Type v} {G : SimpleGraph V} : Good G ↔ ∃ F ∈ fams, F.Mem G := by
  refine ⟨Good.fam pats_check, ?_⟩
  rintro ⟨F, hF, l, g, hl, h⟩
  exact Fam.good (List.all_eq_true.1 fams_check F hF) _ rfl hl h

end Granular
