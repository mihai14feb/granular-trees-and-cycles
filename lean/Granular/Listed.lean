import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation

/-!
# The items 2 to 11 of Theorem 16

`Listed G` says that `G` is one of the graphs in the items 2 to 11 of Theorem 16 in the paper. This file contains only definitions and
does not depend on the rest of the project. `ListedGood.lean` proves that these graphs are the ones that can be reduced to the 39
graphs in `baseGraphs`.
-/

namespace Granular
open SimpleGraph
universe u v

/-- The graph `C` with legs. For each `i` a path with `(L i).2` new vertices is attached at one of its ends to the vertex `(L i).1` of
`C`. If `(L i).2 = 0`, there is no such leg. -/
def legs {W ι : Type*} (C : SimpleGraph W) (L : ι → W × ℕ) : SimpleGraph (W ⊕ Σ i, Fin (L i).2) where
  Adj
    | .inl u, .inl v => C.Adj u v
    | .inl u, .inr ⟨i, j⟩ => u = (L i).1 ∧ j.1 = 0
    | .inr ⟨i, j⟩, .inl u => u = (L i).1 ∧ j.1 = 0
    | .inr ⟨i, j⟩, .inr ⟨i', j'⟩ => i = i' ∧ (j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1)
  symm := ⟨by
    rintro (u | ⟨i, j⟩) (v | ⟨i', j'⟩) h
    · exact C.adj_symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (u | ⟨i, j⟩) h
    · exact C.irrefl h
    · have := h.2; omega⟩

/-- The graph `C` with one more vertex `none`, which is joined to the vertices in `A`. -/
def apex {W : Type*} (C : SimpleGraph W) (A : Finset W) : SimpleGraph (Option W) where
  Adj
    | some u, some v => C.Adj u v
    | some u, none => u ∈ A
    | none, some u => u ∈ A
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · exact h
    · exact h
    · exact C.adj_symm h⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact C.irrefl h⟩

/-- The cycle with `m + 3` vertices and a triangle on the edge between the vertices `0` and `1`. -/
def cycleTri (m : ℕ) : SimpleGraph (Option (Fin (m + 3))) := apex (cycleGraph (m + 3)) {0, 1}

/-- A path with four vertices and one more vertex joined to all of them. -/
def fan : SimpleGraph (Option (Fin 4)) := apex (pathGraph 4) Finset.univ

/-- A triangle and a triangle on each of its edges. The vertex `inr i` is joined to the vertices of the first triangle other than
`inl i`. -/
def triTri : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr j => i ≠ j
    | .inr i, .inl j => i ≠ j
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact fun e => h e.symm
    · exact fun e => h e.symm
    · exact fun e => h e.symm
    · exact h⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact h rfl
    · exact h⟩

/-- **The items 2 to 11 of Theorem 16.** The numbers `a`, `b`, … are the lengths of the legs; a leg of length `0` is no leg. -/
inductive Listed {V : Type v} (G : SimpleGraph V) : Prop
  /-- A cycle with at least three vertices, with at most three legs, all at the same vertex. -/
  | item2 (m a b c : ℕ) (f : G ≃g legs (cycleGraph (m + 3)) ![(0, a), (0, b), (0, c)])
  /-- A cycle with at least four vertices, with one leg at each of two vertices at distance two. -/
  | item3 (m a b : ℕ) (f : G ≃g legs (cycleGraph (m + 4)) ![(0, a + 1), (2, b + 1)])
  /-- The cycle with four vertices, with at most three legs at each of two opposite vertices. -/
  | item4 (a b c a' b' c' : ℕ) (f : G ≃g legs (cycleGraph 4) ![(0, a), (0, b), (0, c), (2, a'), (2, b'), (2, c')])
  /-- The cycle with three vertices, with at most one leg at each vertex. -/
  | item5a (a b c : ℕ) (f : G ≃g legs (cycleGraph 3) ![(0, a), (1, b), (2, c)])
  /-- The cycle with four vertices, with at most one leg at each vertex. -/
  | item5b (a b c d : ℕ) (f : G ≃g legs (cycleGraph 4) ![(0, a), (1, b), (2, c), (3, d)])
  /-- The cycle with six vertices, with one leg at each of two opposite vertices. -/
  | item6a (a b : ℕ) (f : G ≃g legs (cycleGraph 6) ![(0, a + 1), (3, b + 1)])
  /-- The cycle with six vertices, with one leg at each of three alternate vertices. -/
  | item6b (a b c : ℕ) (f : G ≃g legs (cycleGraph 6) ![(0, a + 1), (2, b + 1), (4, c + 1)])
  /-- A cycle with at least three vertices, with a triangle on one edge. -/
  | item7 (m : ℕ) (f : G ≃g cycleTri m)
  /-- The graph in item 7 for the cycle with three vertices, with at most one leg at a vertex of degree three and at most one leg at
  a vertex of degree two. -/
  | item8 (a b : ℕ) (f : G ≃g legs (cycleTri 0) ![(some 0, a), (some 2, b)])
  /-- The graph in item 7 for the cycle with four vertices, with at most one leg at each end of the edge opposite to the edge with
  the triangle. -/
  | item9a (a b : ℕ) (f : G ≃g legs (cycleTri 1) ![(some 2, a), (some 3, b)])
  /-- The graph in item 7 for the cycle with four vertices, with at most one leg at each of two opposite vertices of this cycle. -/
  | item9b (a b : ℕ) (f : G ≃g legs (cycleTri 1) ![(some 0, a), (some 2, b)])
  /-- The graph in item 7 for the cycle with five vertices, with a leg at the vertex opposite to the edge with the triangle. -/
  | item10 (a : ℕ) (f : G ≃g legs (cycleTri 2) ![(some 3, a + 1)])
  /-- The complete graph with four vertices, with at most one leg. -/
  | item11a (a : ℕ) (f : G ≃g legs (completeGraph (Fin 4)) ![(0, a)])
  /-- The fan, with at most one leg at the vertex that is joined to all others. -/
  | item11b (a : ℕ) (f : G ≃g legs fan ![(none, a)])
  /-- A triangle and a triangle on each of its edges. -/
  | item11c (f : G ≃g triTri)

end Granular
