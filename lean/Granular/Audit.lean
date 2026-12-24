import Granular.Main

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

/-- info: 'Granular.GraphLie.d_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Granular.GraphLie.d_formula
