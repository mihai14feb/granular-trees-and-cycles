import Granular.SearchData

/-!
# The table of the search is correct, first half
-/

namespace Granular

set_option maxRecDepth 100000 in
theorem check1 : table baseGraphs part1 forbidden = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem check2 : table baseGraphs part2 (forbidden ++ codes part1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem check3 : table baseGraphs part3 (forbidden ++ codes part1 ++ codes part2) = true := by decide +kernel

end Granular
