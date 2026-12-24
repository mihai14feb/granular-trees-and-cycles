import Granular.SearchData

/-!
# The table of the search is correct, second half
-/

namespace Granular

set_option maxRecDepth 100000 in
theorem check4 : table baseGraphs part4 (forbidden ++ codes part1 ++ codes part2 ++ codes part3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem check5 : table baseGraphs part5 (forbidden ++ codes part1 ++ codes part2 ++ codes part3 ++ codes part4) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem check6 : table baseGraphs part6 (forbidden ++ codes part1 ++ codes part2 ++ codes part3 ++ codes part4 ++ codes part5) =
    true := by decide +kernel

/-- The whole table. -/
def entries : List Entry := part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6

/-- The edges of a cycle through `0, …, g - 1` in this order. -/
def isCyc (g m : ℕ) : Bool := pairs g fun i j => adj m i j == (Nat.beq (i + 1) j || (Nat.beq i 0 && Nat.beq (j + 1) g))

/-- The edges of a path through `0, …, n - 1` in this order. -/
def isPath (n m : ℕ) : Bool := pairs n fun i j => adj m i j == Nat.beq (i + 1) j

set_option maxRecDepth 100000 in
theorem has_cycles : (List.range 10).all (fun g => entries.any fun E => Nat.beq E.n (g + 3) && isCyc E.n E.m) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem has_path : (entries.any fun E => Nat.beq E.n 12 && isPath E.n E.m) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sym_forbidden : (forbidden.all fun q => sym q.1 q.2) = true := by decide +kernel

end Granular
