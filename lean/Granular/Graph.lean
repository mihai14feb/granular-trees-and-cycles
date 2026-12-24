import Granular.DoubleStar
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Sym

/-!
# The complex of a graph

`gr C vs es` adjoins to `C` the vertices of the list `vs` and then the edges of the list `es`. Up to isomorphism the
result does not depend on the order of the lists or on the orientation of the edges. `gcx K G A` is the complex of the
subgraph of `G` induced on the finite set `A`.
-/

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]
namespace Cx

/-- The two complexes are isomorphic. -/
def Eqv (C D : Cx K V) : Prop := Nonempty (Iso C D)

namespace Eqv
variable {C D E : Cx K V}
theorem refl (C : Cx K V) : Eqv C C := ⟨Iso.refl C⟩
theorem symm (h : Eqv C D) : Eqv D C := h.elim fun f => ⟨f.symm⟩
theorem trans (h : Eqv C D) (h' : Eqv D E) : Eqv C E := h.elim fun f => h'.elim fun g => ⟨f.trans g⟩
theorem gran_iff (h : Eqv C D) : C.Gran ↔ D.Gran := h.elim fun f => f.gran_iff
theorem conc_iff (h : Eqv C D) {μ} : C.Conc μ ↔ D.Conc μ := h.elim fun f => f.conc_iff
theorem exact_iff (h : Eqv C D) {μ k} : C.Exact μ k ↔ D.Exact μ k := h.elim fun f => f.exact_iff
theorem addVertex (p : V) (h : Eqv C D) : Eqv (C.addVertex p) (D.addVertex p) := h.elim fun f => ⟨f.addVertex p⟩
theorem addEdge (a b : V) (h : Eqv C D) : Eqv (C.addEdge a b) (D.addEdge a b) := h.elim fun f => ⟨f.addEdge a b⟩
theorem cone (w : V) (h : Eqv C D) : Eqv (C.cone w) (D.cone w) := h.elim fun f => ⟨f.cone w⟩
theorem hang (a b : V) (h : Eqv C D) : Eqv (C.hang a b) (D.hang a b) := (h.addVertex a).addEdge a b
end Eqv

/-- The complex `C` with the vertices `vs` and the edges `es`. -/
def gr (C : Cx K V) (vs : List V) (es : List (V × V)) : Cx K V :=
  es.foldr (fun e D => D.addEdge e.1 e.2) (vs.foldr (fun v D => D.addVertex v) C)

variable {C C' : Cx K V} {vs vs' : List V} {es es' : List (V × V)}

theorem gr_nil (C : Cx K V) : gr C [] [] = C := rfl
theorem gr_edge (C : Cx K V) (vs : List V) (e : V × V) (es : List (V × V)) :
    gr C vs (e :: es) = (gr C vs es).addEdge e.1 e.2 := rfl
theorem gr_vertex (C : Cx K V) (vs : List V) (v : V) : gr C (v :: vs) [] = (gr C vs []).addVertex v := rfl

theorem gr_congr (h : Eqv (gr C vs []) (gr C' vs' [])) (es : List (V × V)) : Eqv (gr C vs es) (gr C' vs' es) := by
  induction es with
  | nil => exact h
  | cons e es ih => exact ih.addEdge _ _

theorem gr_congr_base (h : Eqv C C') (vs : List V) (es : List (V × V)) : Eqv (gr C vs es) (gr C' vs es) := by
  refine gr_congr ?_ es
  induction vs with
  | nil => exact h
  | cons v vs ih => exact ih.addVertex _

theorem gr_perm_edges (h : es.Perm es') : Eqv (gr C vs es) (gr C vs es') := by
  induction h with
  | nil => exact Eqv.refl _
  | cons e _ ih => exact ih.addEdge _ _
  | swap e e' l => exact ⟨swapEE _ _ _ _ _⟩
  | trans _ _ h1 h2 => exact h1.trans h2

/-- The order of the edges and their orientation do not matter. -/
theorem gr_same_edges : ∀ {es es' : List (V × V)}, (es.map fun e => s(e.1, e.2)).Perm (es'.map fun e => s(e.1, e.2)) →
    Eqv (gr C vs es) (gr C vs es')
  | [], es', h => by
    have : es' = [] := by simpa using h.symm.eq_nil
    subst this; exact Eqv.refl _
  | e :: es, es', h => by
    have h1 : s(e.1, e.2) ∈ es'.map fun e => s(e.1, e.2) := h.subset (by simp)
    obtain ⟨e', he', hs⟩ := List.mem_map.1 h1
    have h2 := List.perm_cons_erase he'
    have h3 : (es.map fun e => s(e.1, e.2)).Perm ((es'.erase e').map fun e => s(e.1, e.2)) := by
      have := h.trans (h2.map _)
      rw [List.map_cons, List.map_cons, hs] at this
      exact this.cons_inv
    refine Eqv.trans ?_ (gr_perm_edges h2).symm
    refine ((gr_same_edges h3).addEdge e.1 e.2).trans ?_
    rcases Sym2.eq_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩
    · rw [gr_edge, a, b]; exact Eqv.refl _
    · rw [gr_edge, a, b]; exact ⟨flipE _ _ _⟩

theorem gr_perm_vertices (h : vs.Perm vs') (hn : vs.Nodup) (es : List (V × V)) : Eqv (gr C vs es) (gr C vs' es) := by
  refine gr_congr ?_ es
  induction h with
  | nil => exact Eqv.refl _
  | cons e _ ih => exact (ih (List.nodup_cons.1 hn).2).addVertex _
  | swap e e' l =>
    refine ⟨swapVV _ ?_⟩
    rintro rfl; simp at hn
  | trans h _ h1 h2 => exact (h1 hn).trans (h2 (h.nodup_iff.1 hn))

/-- A vertex that no edge of the list meets can be adjoined at the end. -/
theorem gr_move {p : V} (h : ∀ e ∈ es, e.1 ≠ p ∧ e.2 ≠ p) : Eqv (gr C (p :: vs) es) ((gr C vs es).addVertex p) := by
  induction es with
  | nil => exact Eqv.refl _
  | cons e es ih =>
    have h1 := h e (by simp)
    exact ((ih fun e he => h e (by simp [he])).addEdge _ _).trans ⟨(swapVE _ h1.1 h1.2).symm⟩

theorem gr_free {p : V} (hC : C.Free p) (hv : p ∉ vs) (he : ∀ e ∈ es, e.1 ≠ p ∧ e.2 ≠ p) : (gr C vs es).Free p := by
  induction es with
  | nil =>
    induction vs with
    | nil => exact hC
    | cons v vs ih =>
      simp only [List.mem_cons, not_or] at hv
      exact (ih hv.2).addVertex hv.1
  | cons e es ih =>
    have h1 := he e (by simp)
    exact (ih fun e he' => he e (by simp [he'])).addEdge h1.1.symm h1.2.symm

section graph
variable (K) (G : SimpleGraph V) (A : Finset V)
open Classical in
/-- The edges of `G` inside `A`, with some orientation. -/
noncomputable def edgesIn : List (V × V) := (A.sym2.filter (· ∈ G.edgeSet)).toList.map Quot.out

/-- The complex of the subgraph of `G` induced on `A`. -/
noncomputable def gcx : Cx K V := gr pt A.toList (edgesIn G A)

theorem edgesIn_map : (edgesIn G A).map (fun e => s(e.1, e.2)) = by
    classical exact (A.sym2.filter (· ∈ G.edgeSet)).toList := by
  classical
  rw [edgesIn, List.map_map]
  conv_rhs => rw [← List.map_id (Finset.toList _)]
  refine List.map_congr_left fun e _ => ?_
  exact Quot.out_eq e

theorem mem_edgesIn {e : Sym2 V} : e ∈ (edgesIn G A).map (fun e => s(e.1, e.2)) ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ A := by
  classical
  rw [edgesIn_map]; simp [Finset.mem_sym2_iff, and_comm]

theorem nodup_edgesIn : ((edgesIn G A).map (fun e => s(e.1, e.2))).Nodup := by
  classical
  rw [edgesIn_map]; exact Finset.nodup_toList _

variable {K G A}
theorem gcx_eqv (hv : vs.Nodup) (hA : ∀ x, x ∈ vs ↔ x ∈ A) (he : (es.map fun e => s(e.1, e.2)).Nodup)
    (hG : ∀ e, e ∈ (es.map fun e => s(e.1, e.2)) ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ A) : Eqv (gcx K G A) (gr pt vs es) := by
  refine (gr_perm_vertices ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hv).2 fun x => ?_)
    (Finset.nodup_toList _) _).trans (gr_same_edges ((List.perm_ext_iff_of_nodup (nodup_edgesIn G A) he).2 fun e => ?_))
  · rw [Finset.mem_toList, hA]
  · rw [mem_edgesIn, hG]

theorem edgesIn_ne {p : V} (hp : p ∉ A) : ∀ e ∈ edgesIn G A, e.1 ≠ p ∧ e.2 ≠ p := by
  intro e he
  have := ((mem_edgesIn G A).1 (List.mem_map_of_mem he)).2
  exact ⟨fun h => hp (h ▸ this e.1 (by simp)), fun h => hp (h ▸ this e.2 (by simp))⟩

theorem gcx_free {p : V} (hp : p ∉ A) : (gcx K G A).Free p :=
  gr_free (free_pt p) (by simpa using hp) (edgesIn_ne hp)

/-- A vertex without neighbours in `A`. -/
theorem gcx_isolated {p : V} (hp : p ∈ A) (h : ∀ x ∈ A, ¬ G.Adj p x) :
    Eqv (gcx K G A) ((gcx K G (A.erase p)).addVertex p) := by
  refine (gcx_eqv (vs := p :: (A.erase p).toList) (es := edgesIn G (A.erase p)) ?_ ?_ (nodup_edgesIn _ _) ?_).trans
    (gr_move (edgesIn_ne (by simp)))
  · simp [Finset.nodup_toList]
  · intro x; by_cases h : x = p <;> simp [h, hp]
  · intro e
    rw [mem_edgesIn]
    refine and_congr_right fun he => ⟨fun h' x hx => Finset.mem_of_mem_erase (h' x hx), fun h' x hx => ?_⟩
    refine Finset.mem_erase.2 ⟨?_, h' x hx⟩
    rintro rfl
    obtain ⟨y, rfl⟩ := hx
    exact h y (h' y (by simp)) he

/-- A vertex with exactly one neighbour in `A`. -/
theorem gcx_leaf {p r : V} (hp : p ∈ A) (hr : r ∈ A) (hpr : G.Adj p r) (h : ∀ x ∈ A, G.Adj p x → x = r) :
    Eqv (gcx K G A) ((gcx K G (A.erase p)).hang p r) := by
  refine (gcx_eqv (vs := p :: (A.erase p).toList) (es := (p, r) :: edgesIn G (A.erase p)) ?_ ?_ ?_ ?_).trans
    ((gr_move (edgesIn_ne (by simp))).addEdge p r)
  · simp [Finset.nodup_toList]
  · intro x; by_cases h : x = p <;> simp [h, hp]
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h' => ?_, nodup_edgesIn _ _⟩
    have := ((mem_edgesIn _ _).1 h').2 p (by simp)
    simp at this
  · intro e
    rw [List.map_cons, List.mem_cons, mem_edgesIn]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · refine ⟨hpr, fun x hx => ?_⟩
        rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
      · exact ⟨h1, fun x hx => Finset.mem_of_mem_erase (h2 x hx)⟩
    · rintro ⟨h1, h2⟩
      by_cases hpe : p ∈ e
      · obtain ⟨y, rfl⟩ := hpe
        exact Or.inl (by rw [h y (h2 y (by simp)) h1])
      · exact Or.inr ⟨h1, fun x hx => Finset.mem_erase.2 ⟨fun h => hpe (h ▸ hx), h2 x hx⟩⟩
end graph

end Cx
end Granular
