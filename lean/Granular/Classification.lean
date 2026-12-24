import Granular.Necessity
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The classification of granular forests
-/

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K]

section comb
open SimpleGraph
variable {H : SimpleGraph V} {u v : V}

/-- Two vertices with a common neighbour in a forest have distance two. -/
theorem dist_two (hH : H.IsAcyclic) (huv : u ≠ v) : (∃ w, H.Adj u w ∧ H.Adj w v) ↔ H.Reachable u v ∧ H.dist u v = 2 := by
  constructor
  · rintro ⟨w, h1, h2⟩
    have hr : H.Reachable u v := h1.reachable.trans h2.reachable
    refine ⟨hr, ?_⟩
    obtain ⟨p, hp, hl⟩ := hr.exists_path_of_dist
    have hu := congrArg Subtype.val ((hH.subsingleton_path u v).elim ⟨p, hp⟩ ⟨_, two_path huv h1 h2⟩)
    rw [← hl, show p = _ from hu]; rfl
  · rintro ⟨hr, h⟩
    obtain ⟨p, hp, hl⟩ := hr.exists_path_of_dist
    rw [h] at hl
    match p, hl with
    | .cons h1 (.cons h2 .nil), _ => exact ⟨_, h1, h2⟩

theorem big_iff [H.LocallyFinite] : Big H u ↔ 3 ≤ H.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, show 3 ≤ (H.neighborFinset u).card ↔ 2 < (H.neighborFinset u).card from Iff.rfl,
    Finset.two_lt_card]
  constructor
  · rintro ⟨x, y, z, a, b, c, d, e, f⟩
    exact ⟨x, by simpa using d, y, by simpa using e, z, by simpa using f, a, b, c⟩
  · rintro ⟨x, d, y, e, z, f, a, b, c⟩
    exact ⟨x, y, z, a, b, c, by simpa using d, by simpa using e, by simpa using f⟩

/-- Three vertices of a forest with pairwise common neighbours have one common neighbour. -/
theorem three_big (hH : H.IsAcyclic) {w c d : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (c1 : H.Adj u c)
    (c2 : H.Adj c v) (d1 : H.Adj v d) (d2 : H.Adj d w) (hc : ¬ Big H c) (h : ∃ e, H.Adj u e ∧ H.Adj e w) : False := by
  by_cases hcd : c = d
  · subst hcd; exact hc ⟨u, v, w, huv, huw, hvw, c1.symm, c2, d2⟩
  have hud : u ≠ d := by rintro rfl; exact no_triangle hH c1 c2 d1.symm
  have hcw : c ≠ w := by rintro rfl; exact no_triangle hH d1 d2 c2.symm
  obtain ⟨e, e1, e2⟩ := h
  have hp : (Walk.cons c1 (Walk.cons c2 (Walk.cons d1 (Walk.cons d2 Walk.nil)))).IsPath := by
    simp [Walk.cons_isPath_iff, c1.ne, c2.ne, d1.ne, d2.ne, huv, huw, hvw, hcd, hud, hcw]
  have := congrArg (fun p => Walk.length (Subtype.val p)) ((hH.subsingleton_path u w).elim ⟨_, hp⟩ ⟨_, two_path huw e1 e2⟩)
  simp at this

end comb

namespace Cx
variable [DecidableEq V]

/-- **Necessity.** In a granular forest, any two connected vertices of degree at least three have a common neighbour. -/
theorem close_of_gran {G : SimpleGraph V} {A : Finset V} (hG : G.IsAcyclic) (hgr : (gcx K G A).Gran) :
    Close (inside G A) := by
  intro u v huv hbu hbv hr
  by_contra hno
  push Not at hno
  have hH : (inside G A).IsAcyclic := hG.anti (inside_le G A)
  obtain ⟨p, hp⟩ := hr.exists_isPath
  obtain ⟨ps, hs, he⟩ := interior p hp huv
  obtain ⟨x₁, x₂, hx, hx1, hx2, ax1, ax2⟩ := hbu.two p.snd
  obtain ⟨y₁, y₂, hy, hy1, hy2, ay1, ay2⟩ := hbv.two p.penultimate
  have nx : ∀ x, x ≠ p.snd → (inside G A).Adj u x → x ∉ p.support := fun x h1 h2 h3 =>
    h1 (hH.eq_snd_of_adj_start hp h2 h3)
  have ny : ∀ y, y ≠ p.penultimate → (inside G A).Adj v y → y ∉ p.support := fun y h1 h2 h3 =>
    h1 (hH.eq_penultimate_of_adj_end hp h2 h3)
  have nxy : ∀ x y, (inside G A).Adj u x → (inside G A).Adj v y → x ≠ y := by
    rintro x _ h1 h2 rfl; exact hno x h1 h2.symm
  have mx1 := nx _ hx1 ax1
  have mx2 := nx _ hx2 ax2
  have my1 := ny _ hy1 ay1
  have my2 := ny _ hy2 ay2
  have hpn := hp.support_nodup
  rw [hs] at mx1 mx2 my1 my2 hpn
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or] at mx1 mx2 my1 my2
  simp only [List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_append,
    List.nodup_nil, not_false_eq_true, true_and, and_true] at hpn
  obtain ⟨⟨hups, -⟩, hps, hvps⟩ := hpn
  have hvps : v ∉ ps := fun h => hvps v h v rfl rfl
  have hlen : ps.length ≠ 1 := by
    intro hl
    match ps, hl with
    | [w], _ =>
      simp only [pathE, List.map_cons, List.map_nil] at he
      exact hno w (p.adj_of_mem_edges (by simp [he])) (p.adj_of_mem_edges (by simp [he]))
  have hL : (ps ++ [x₁, x₂, y₁, y₂, u, v]).Nodup := by
    refine List.nodup_append.2 ⟨hps, ?_, ?_⟩
    · simp [hx, hy, huv, mx1, mx2, my1, my2, nxy _ _ ax1 ay1, nxy _ _ ax1 ay2, nxy _ _ ax2 ay1, nxy _ _ ax2 ay2]
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mx1.2.1 ha
      · exact mx2.2.1 ha
      · exact my1.2.1 ha
      · exact my2.2.1 ha
      · exact hups ha
      · exact hvps ha
  obtain ⟨μ, h0, hnc⟩ := dog_bone (K := K) hL hlen
  -- the tree spanned by the dog bone
  set L := ps ++ [x₁, x₂, y₁, y₂, u, v] with hLdef
  set E := pathE u ps v ++ [(x₁, u), (x₂, u), (y₁, v), (y₂, v)] with hE
  have hEm : (E.map fun e => s(e.1, e.2)) = p.edges ++ [s(x₁, u), s(x₂, u), s(y₁, v), s(y₂, v)] := by
    rw [hE, List.map_append, ← he]; rfl
  have hEH : ∀ e ∈ E.map (fun e => s(e.1, e.2)), e ∈ (inside G A).edgeSet := by
    intro e h
    rw [hEm] at h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | rfl | rfl | rfl | rfl
    · exact p.edges_subset_edgeSet h
    · exact ax1.symm
    · exact ax2.symm
    · exact ay1.symm
    · exact ay2.symm
  have hsup : ∀ x, x ∈ p.support → x ∈ L := by
    intro x h
    rw [hs] at h
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    simp only [hLdef, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hEL : ∀ e ∈ E.map (fun e => s(e.1, e.2)), ∀ x ∈ e, x ∈ L := by
    intro e h x hxe
    rw [hEm] at h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | rfl | rfl | rfl | rfl
    · exact hsup x (p.mem_support_of_mem_edges h hxe)
    all_goals
      rcases Sym2.mem_iff.1 hxe with rfl | rfl <;> simp [hLdef]
  let T : SimpleGraph V := SimpleGraph.fromEdgeSet {e | e ∈ E.map fun e => s(e.1, e.2)}
  have hT : ∀ a b, T.Adj a b ↔ s(a, b) ∈ E.map (fun e => s(e.1, e.2)) := by
    intro a b
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨fun h => h.1, fun h => ⟨h, (show (inside G A).Adj a b from hEH _ h).ne⟩⟩
  have hTH : T ≤ inside G A := fun a b h => hEH _ ((hT a b).1 h)
  have hreach : ∀ x ∈ L, T.Reachable u x := by
    have hsupR : ∀ x ∈ p.support, T.Reachable u x := by
      intro x hx
      have hpT : ∀ e ∈ p.edges, e ∈ T.edgeSet := by
        intro e
        induction e with | _ a b => exact fun h => (hT a b).2 (by rw [hEm]; simp [h])
      have hx' : x ∈ (p.transfer T hpT).support := by rwa [SimpleGraph.Walk.support_transfer]
      exact ⟨(p.transfer T hpT).takeUntil x hx'⟩
    have hv := hsupR v p.end_mem_support
    intro x hx
    simp only [hLdef, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsupR x (by rw [hs]; simp [hx])
    · exact (((hT _ _).2 (by rw [hEm]; simp)).reachable : T.Reachable x u).symm
    · exact (((hT _ _).2 (by rw [hEm]; simp)).reachable : T.Reachable x u).symm
    · exact hv.trans (((hT _ _).2 (by rw [hEm]; simp)).reachable : T.Reachable x v).symm
    · exact hv.trans (((hT _ _).2 (by rw [hEm]; simp)).reachable : T.Reachable x v).symm
    · exact SimpleGraph.Reachable.refl _
    · exact hv
  have hLA : ∀ x ∈ L, x ∈ A := by
    intro x hx
    simp only [hLdef, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl | rfl | rfl | rfl | rfl
    · have hx' : x ∈ p.support := by rw [hs]; simp [hx]
      by_cases hxu : x = u
      · subst hxu; exact ax1.2.1
      obtain ⟨w, hw⟩ : ∃ w, (inside G A).Adj x w := by
        have hn : ¬ (p.takeUntil x hx').Nil := fun h => hxu h.eq.symm
        exact ⟨_, ((p.takeUntil x hx').adj_penultimate hn).symm⟩
      exact hw.2.1
    · exact ax1.2.2
    · exact ax2.2.2
    · exact ay1.2.2
    · exact ay2.2.2
    · exact ax1.2.1
    · exact ay1.2.1
  have hEnd : (E.map fun e => s(e.1, e.2)).Nodup := by
    rw [hEm]
    refine List.nodup_append.2 ⟨hp.isTrail.edges_nodup, ?_, ?_⟩
    · simp [hx, hy, mx1, mx2, my1, nxy _ _ ax1 ay1, nxy _ _ ax1 ay2, nxy _ _ ax2 ay1, nxy _ _ ax2 ay2, huv]
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      have key : ∀ x y, a = s(x, y) → x ∈ p.support := fun x y h => p.fst_mem_support_of_mem_edges (h ▸ ha)
      rcases hb with h | h | h | h
      · exact nx _ hx1 ax1 (key _ _ h)
      · exact nx _ hx2 ax2 (key _ _ h)
      · exact ny _ hy1 ay1 (key _ _ h)
      · exact ny _ hy2 ay2 (key _ _ h)
  have hiso : Eqv (gcx K G L.toFinset) (gr pt L E) := by
    refine gcx_eqv hL (by simp) hEnd fun e => ⟨fun h => ⟨?_, fun x hx => by simpa using hEL e h x hx⟩, ?_⟩
    · have := hEH e h
      induction e with | _ a b => exact this.1
    · rintro ⟨h1, h2⟩
      induction e with | _ a b =>
      have ha : a ∈ L := by simpa using h2 a (by simp)
      have hb : b ∈ L := by simpa using h2 b (by simp)
      refine (hT a b).1 (adj_of_reachable hH hTH ((hreach a ha).symm.trans (hreach b hb)) ⟨h1, hLA a ha, hLA b hb⟩)
  refine hnc (hiso.conc_iff.1 ?_)
  obtain ⟨κ, h⟩ := hgr μ
  refine ⟨κ, fun k hk => ?_⟩
  have hsub : L.toFinset ⊆ A := fun x hx => hLA x (by simpa using hx)
  refine (gcx_restrict (A \ L.toFinset) (fun x hx => h0 x ?_) (fun x hx => (Finset.mem_sdiff.1 hx).2)).1 ?_
  · simpa using (Finset.mem_sdiff.1 hx).2
  · rw [Finset.union_sdiff_of_subset hsub]; exact h k hk

variable [Fintype V] {G : SimpleGraph V}

omit [DecidableEq V] [Field K] in
theorem inside_univ (G : SimpleGraph V) : inside G Finset.univ = G := by
  ext x y; simp [inside]

/-- **Granular forests**, in characteristic zero. -/
theorem forest_gran_iff [CharZero K] [G.LocallyFinite] (hG : G.IsAcyclic) :
    (gcx K G Finset.univ).Gran ↔
      ∀ u v, u ≠ v → 3 ≤ G.degree u → 3 ≤ G.degree v → G.Reachable u v → G.dist u v = 2 := by
  have h : (gcx K G Finset.univ).Gran ↔ Close G :=
    ⟨fun h => by simpa [inside_univ] using close_of_gran hG h, fun h => gran_forest hG _ (by rwa [inside_univ])⟩
  rw [h]
  constructor
  · intro hc u v huv hu hv hr
    exact ((dist_two hG huv).1 (hc u v huv (big_iff.2 hu) (big_iff.2 hv) hr)).2
  · intro hc u v huv hu hv hr
    exact (dist_two hG huv).2 ⟨hr, hc u v huv (big_iff.1 hu) (big_iff.1 hv) hr⟩

/-- **Granular trees**, in characteristic zero: a tree is granular if and only if it has at most one vertex of degree at
least three, or exactly two such vertices and their distance is two. -/
theorem tree_gran_iff [CharZero K] [G.LocallyFinite] (hG : G.IsTree) :
    (gcx K G Finset.univ).Gran ↔
      (∀ u v, 3 ≤ G.degree u → 3 ≤ G.degree v → u = v) ∨
      ∃ u v, u ≠ v ∧ G.dist u v = 2 ∧ ∀ w, 3 ≤ G.degree w ↔ w = u ∨ w = v := by
  rw [forest_gran_iff hG.isAcyclic]
  constructor
  · intro h
    by_cases h1 : ∀ u v, 3 ≤ G.degree u → 3 ≤ G.degree v → u = v
    · exact Or.inl h1
    push Not at h1
    obtain ⟨u, v, hu, hv, huv⟩ := h1
    refine Or.inr ⟨u, v, huv, h u v huv hu hv (hG.connected.preconnected u v), fun w => ⟨fun hw => ?_, ?_⟩⟩
    · by_contra hcon
      push Not at hcon
      have hr := hG.connected.preconnected
      obtain ⟨c, c1, c2⟩ := (dist_two hG.isAcyclic huv).2 ⟨hr _ _, h u v huv hu hv (hr _ _)⟩
      obtain ⟨d, d1, d2⟩ := (dist_two hG.isAcyclic hcon.2.symm).2 ⟨hr _ _, h v w hcon.2.symm hv hw (hr _ _)⟩
      exact three_big hG.isAcyclic huv hcon.1.symm hcon.2.symm c1 c2 d1 d2 (fun hc => by
        have := h c u c1.ne' (big_iff.1 hc) hu (hr _ _)
        rw [SimpleGraph.dist_eq_one_iff_adj.2 c1.symm] at this; omega)
        ((dist_two hG.isAcyclic hcon.1.symm).2 ⟨hr _ _, h u w hcon.1.symm hu hw (hr _ _)⟩)
    · rintro (rfl | rfl) <;> assumption
  · rintro (h | ⟨a, b, hab, hd, h⟩) u v huv hu hv -
    · exact (huv (h u v hu hv)).elim
    · rcases (h u).1 hu with rfl | rfl <;> rcases (h v).1 hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hd
      · rw [SimpleGraph.dist_comm]; exact hd
      · exact (huv rfl).elim

end Cx
end Granular
