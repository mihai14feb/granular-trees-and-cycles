import Granular.Main
import Granular.CycleHomology
import Granular.Poincare
import Granular.Nicolai
import Granular.StarChar

/-!
# Axioms

The build fails if one of the main theorems uses anything besides the three standard axioms of Lean. In particular
`sorry` and `native_decide` are excluded.
-/

/-- info: 'Granular.isGranular_cycleGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.isGranular_cycleGraph

/-- info: 'Granular.cycleGraph_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.cycleGraph_degree

/-- info: 'Granular.isGranular_forest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.isGranular_forest_iff

/-- info: 'Granular.isGranular_tree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.isGranular_tree_iff

/-- info: 'Granular.isGranular_connected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.isGranular_connected_iff

/-- info: 'Granular.isGranular_iff_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.isGranular_iff_components

/-- info: 'Granular.isGranular_iff_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.isGranular_iff_classification

/-- info: 'Granular.listed_iff_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.listed_iff_good

/-- info: 'Granular.isGranular_connected_iff_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.isGranular_connected_iff_listed

/-- info: 'Granular.isGranular_iff_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.isGranular_iff_listed

/-- info: 'Granular.GraphLie.d_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.GraphLie.d_formula

/-- info: 'Granular.cycleGraph_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.cycleGraph_finrank

/-- info: 'Granular.cycleGraph_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.cycleGraph_total

/-- info: 'Granular.cycleGraph_total'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.cycleGraph_total'

/-- info: 'Granular.not_isGranular_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.not_isGranular_star

/-- info: 'Granular.cycleGraph_poincare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.cycleGraph_poincare

/-- info: 'Granular.finrank_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.finrank_weight

/-- info: 'Granular.poincare_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.poincare_three

/-- info: 'Granular.nicolai_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.nicolai_sector

/-- info: 'Granular.nicolai_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.nicolai_total

/-- info: 'Granular.Fermi.c_cd_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.Fermi.c_cd_anticomm

/-- info: 'Granular.Fermi.mem_sector_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.Fermi.mem_sector_iff
