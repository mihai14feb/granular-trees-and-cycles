import Granular.Graph
import Granular.StarTwo

/-!
# Granular forests: sufficiency

A forest in which any two connected vertices of degree at least three have a common neighbour is granular in
characteristic zero. The proof is by induction. A longest path ends either in a pendant path of length two, which is
removed by `gran_leaf` and `gran_leg`, or in a component that is a star or a double star.
-/

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]

section comb
open SimpleGraph
variable {G H H' : SimpleGraph V} {A B : Finset V}

/-- The edges of `G` with both ends in `A`, as a graph on the same vertices. -/
def inside (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ A ∧ y ∈ A
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

omit [DecidableEq V] in
theorem inside_le (G : SimpleGraph V) (A : Finset V) : inside G A ≤ G := fun _ _ h => h.1
omit [DecidableEq V] in
theorem inside_mono (h : B ⊆ A) : inside G B ≤ inside G A := fun _ _ h' => ⟨h'.1, h h'.2.1, h h'.2.2⟩

/-- `u` has at least three neighbours. -/
def Big (H : SimpleGraph V) (u : V) : Prop := ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ H.Adj u x ∧ H.Adj u y ∧ H.Adj u z

/-- Any two connected vertices with at least three neighbours have a common neighbour. -/
def Close (H : SimpleGraph V) : Prop :=
  ∀ u v, u ≠ v → Big H u → Big H v → H.Reachable u v → ∃ w, H.Adj u w ∧ H.Adj w v

omit [DecidableEq V] in
theorem two_path {u v w : V} (huv : u ≠ v) (h1 : H.Adj u w) (h2 : H.Adj w v) :
    (Walk.cons h1 (Walk.cons h2 Walk.nil)).IsPath := by
  simp [Walk.cons_isPath_iff, h1.ne, h2.ne, huv]

omit [DecidableEq V] in
theorem Close.mono (hH : H.IsAcyclic) (hc : Close H) (hle : H' ≤ H) : Close H' := by
  rintro u v huv ⟨x, y, z, a, b, c, d, e, f⟩ ⟨x', y', z', a', b', c', d', e', f'⟩ hr
  obtain ⟨w, h1, h2⟩ := hc u v huv ⟨x, y, z, a, b, c, hle d, hle e, hle f⟩ ⟨x', y', z', a', b', c', hle d', hle e', hle f'⟩
    (hr.mono hle)
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hu := congrArg Subtype.val ((hH.subsingleton_path u v).elim ⟨p.mapLe hle, hp.mapLe hle⟩ ⟨_, two_path huv h1 h2⟩)
  have he : p.edges = [s(u, w), s(w, v)] := by
    rw [← Walk.edges_mapLe_eq_edges hle p]
    rw [show p.mapLe hle = _ from hu]; simp
  exact ⟨w, p.adj_of_mem_edges (by simp [he]), p.adj_of_mem_edges (by simp [he])⟩

omit [DecidableEq V] in
theorem no_triangle (hH : H.IsAcyclic) {a b c : V} (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj a c) : False := by
  have := hH.eq_snd_of_adj_start (two_path h3.ne h1 h2) h3 (by simp)
  simp at this
  exact h2.ne this.symm

/-- `p` is at least as long as every path. -/
def Longest {x y : V} (p : H.Walk x y) : Prop := ∀ (u v : V) (q : H.Walk u v), q.IsPath → q.length ≤ p.length

variable {x y q r s w : V}

theorem end_leaf (hH : H.IsAcyclic) {h : H.Adj x q} {p : H.Walk q y} (hp : (Walk.cons h p).IsPath)
    (hm : Longest (Walk.cons h p)) {z : V} (hz : H.Adj x z) : z = q := by
  by_cases hs : z ∈ (Walk.cons h p).support
  · simpa using hH.eq_snd_of_adj_start hp hz hs
  · have := hm _ _ (Walk.cons hz.symm (Walk.cons h p)) ((Walk.cons_isPath_iff _ _).2 ⟨hp, hs⟩)
    simp at this

theorem next_leaf (hH : H.IsAcyclic) {h : H.Adj x q} {p : H.Walk q y} (hp : (Walk.cons h p).IsPath)
    (hm : Longest (Walk.cons h p)) {z : V} (hz : H.Adj q z) (hs : z ∉ p.support) {t : V} (ht : H.Adj z t) : t = q := by
  have hp' := ((Walk.cons_isPath_iff _ _).1 hp).1
  exact end_leaf hH (h := hz.symm) (p := p) ((Walk.cons_isPath_iff _ _).2 ⟨hp', hs⟩)
    (fun u v q hq => by simpa using hm u v q hq) ht

/-- One side of a double star. -/
theorem side_leaf (hH : H.IsAcyclic) {h : H.Adj x q} {p : H.Walk q y} (hp : (Walk.cons h p).IsPath)
    (hm : Longest (Walk.cons h p)) (hqs : q ≠ s) (h1 : H.Adj q w) (h2 : H.Adj w s) (h3 : H.Adj s y)
    (hy : ∀ t, H.Adj y t → t = s) {z : V} (hz : H.Adj q z) (hzw : z ≠ w) {t : V} (ht : H.Adj z t) : t = q := by
  have hp' := ((Walk.cons_isPath_iff _ _).1 hp).1
  refine next_leaf hH hp hm hz (fun hs => hzw ?_) ht
  have hyw : y ≠ w := by rintro rfl; exact hqs (hy q h1.symm)
  have hyq : y ≠ q := by rintro rfl; exact h2.ne (hy w h1)
  have hpath : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).IsPath := by
    simp [Walk.cons_isPath_iff, h1.ne, h2.ne, h3.ne, hqs, hyw.symm, hyq.symm]
  have hu : p = _ := congrArg Subtype.val ((hH.subsingleton_path q y).elim ⟨p, hp'⟩ ⟨_, hpath⟩)
  have := hH.eq_snd_of_adj_start hp' hz hs
  rw [hu] at this
  simpa using this

end comb

namespace Cx

/-- A leaf at every vertex of the list. -/
@[reducible] def conesL (ws : List V) (C : Cx K V) : Cx K V := ws.foldr (fun w D => D.cone w) C

theorem Free.conesL {p : V} {C : Cx K V} (h : C.Free p) : ∀ {ws : List V}, p ∉ ws → (C.conesL ws).Free p
  | [], _ => h
  | w :: ws, hw => by
    simp only [List.mem_cons, not_or] at hw
    exact (Free.conesL h hw.2).cone hw.1

theorem conesL_congr {C D : Cx K V} (h : Eqv C D) : ∀ ws : List V, Eqv (C.conesL ws) (D.conesL ws)
  | [] => h
  | w :: ws => (conesL_congr h ws).cone w

theorem conesL_hang (C : Cx K V) (p r : V) : ∀ {ws : List V}, p ∉ ws → Eqv ((C.hang p r).conesL ws) ((C.conesL ws).hang p r)
  | [], _ => Eqv.refl _
  | w :: ws, hw => by
    simp only [List.mem_cons, not_or] at hw
    exact ((conesL_hang C p r hw.2).cone w).trans ⟨coneHang _ (Ne.symm hw.1) r⟩

theorem conesL_one (C : Cx K V) (u : V) : ∀ {ws : List V}, (∀ x ∈ ws, x = u) → C.conesL ws = C.cones u ws.length
  | [], _ => rfl
  | w :: ws, hw => by
    have h1 : w = u := hw w (by simp)
    have h2 := conesL_one C u (ws := ws) fun x hx => hw x (by simp [hx])
    subst h1
    change (C.conesL ws).cone w = (C.cones w ws.length).cone w
    rw [h2]

theorem conesL_two (C : Cx K V) (u v : V) : ∀ {ws : List V}, (∀ x ∈ ws, x = u ∨ x = v) →
    ∃ a b, Eqv (C.conesL ws) ((C.cones v b).cones u a)
  | [], _ => ⟨0, 0, Eqv.refl _⟩
  | w :: ws, hw => by
    obtain ⟨a, b, h⟩ := conesL_two C u v (ws := ws) fun x hx => hw x (by simp [hx])
    rcases hw w (by simp) with rfl | rfl
    · exact ⟨a + 1, b, h.cone w⟩
    · exact ⟨a, b + 1, (h.cone w).trans ⟨conesC _ u w a⟩⟩

section
variable {G : SimpleGraph V}

/-- Leaves attached to vertices of `S` may be removed, if all further leaves at `S` are allowed. -/
theorem gran_leaves (S : V → Prop) (L : Finset V) : ∀ A : Finset V, L ⊆ A → (∀ l ∈ L, ¬ S l) →
    (∀ l ∈ L, ∃ u ∈ A, S u ∧ G.Adj l u ∧ ∀ x ∈ A, G.Adj l x → x = u) →
    (∀ ws : List V, (∀ x ∈ ws, S x) → ((gcx K G (A \ L)).conesL ws).Gran) →
    ∀ ws : List V, (∀ x ∈ ws, S x) → ((gcx K G A).conesL ws).Gran := by
  induction L using Finset.induction_on with
  | empty => intro A _ _ _ h; simpa using h
  | insert l L hl ih =>
    intro A hA hS hL h
    have hlA : l ∈ A := hA (by simp)
    obtain ⟨u, huA, hu, hadj, huniq⟩ := hL l (by simp)
    have key := ih (A.erase l) (fun x hx => Finset.mem_erase.2 ⟨fun e => hl (e ▸ hx), hA (by simp [hx])⟩)
      (fun x hx => hS x (by simp [hx])) (fun x hx => by
        obtain ⟨t, htA, ht, h1, h2⟩ := hL x (by simp [hx])
        exact ⟨t, Finset.mem_erase.2 ⟨fun e => hS l (by simp) (e ▸ ht), htA⟩, ht, h1,
          fun z hz => h2 z (Finset.mem_of_mem_erase hz)⟩)
      (fun ws hws => by
        have := h ws hws
        rwa [show A \ insert l L = A.erase l \ L by ext x; simp; tauto] at this)
    intro ws hws
    have hlw : l ∉ ws := fun h => hS l (by simp) (hws l h)
    rw [((conesL_congr (gcx_leaf (K := K) hlA huA hadj huniq) ws).trans (conesL_hang _ _ _ hlw)).gran_iff]
    refine gran_leaf ((gcx_free (by simp)).conesL hlw) hadj.ne' (key ws hws) (key (u :: ws) ?_)
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hu
    · exact hws x hx

/-- A pendant path of length two. -/
theorem gran_pendant {A : Finset V} {x q r : V} (hx : x ∈ A) (hq : q ∈ A) (hr : r ∈ A) (hxq : G.Adj x q)
    (hqr : G.Adj q r) (hxr : x ≠ r) (h1 : ∀ z ∈ A, G.Adj x z → z = q) (h2 : ∀ z ∈ A, G.Adj q z → z = x ∨ z = r)
    (H1 : (gcx K G (A.erase x)).Gran) (H2 : (gcx K G ((A.erase x).erase q)).Gran) : (gcx K G A).Gran := by
  have e := gcx_leaf (K := K) (G := G) (A := A.erase x) (p := q) (r := r) (by simp [hq, hxq.ne'])
    (by simp [hr, hxr.symm]) hqr (fun z hz hz' => by
      simp only [Finset.mem_erase] at hz
      exact (h2 z hz.2 hz').resolve_left hz.1)
  rw [(gcx_leaf hx hq hxq h1).gran_iff]
  refine gran_leaf (gcx_free (by simp)) hxq.ne' H1 ?_
  rw [(e.cone q).gran_iff]
  exact gran_leg (gcx_free (by simp)) hqr.ne' H2

/-- A component that is a star. -/
theorem gran_star_component [CharZero K] {A : Finset V} {q : V} (hq : q ∈ A)
    (h : ∀ z ∈ A, G.Adj q z → ∀ t ∈ A, G.Adj z t → t = q)
    (H : ∀ B ⊂ A, (gcx K G B).Gran) : (gcx K G A).Gran := by
  classical
  refine gran_leaves (· = q) (A.filter (G.Adj q)) A (Finset.filter_subset _ _) ?_ ?_ ?_ [] (by simp)
  · intro l hl; exact (Finset.mem_filter.1 hl).2.ne'
  · intro l hl
    have hl := Finset.mem_filter.1 hl
    exact ⟨q, hq, rfl, hl.2.symm, h l hl.1 hl.2⟩
  · intro ws hws
    have hq' : q ∈ A \ A.filter (G.Adj q) := by simp [hq]
    have e := gcx_isolated (K := K) (G := G) hq' (by intro x hx; simp at hx; tauto)
    rw [(conesL_congr e ws).gran_iff, conesL_one _ q hws]
    refine gran_star (fun m hm _ => by exact_mod_cast hm.ne') (gcx_free (by simp)) (H _ ?_)
    exact (Finset.erase_ssubset hq').trans_subset Finset.sdiff_subset

/-- A component that is a double star. -/
theorem gran_double_component [CharZero K] {A : Finset V} {q s w : V} (hq : q ∈ A) (hs : s ∈ A) (hw : w ∈ A)
    (hqs : q ≠ s) (h1 : G.Adj q w) (h2 : G.Adj w s) (h3 : ¬ G.Adj q s) (hwn : ∀ z ∈ A, G.Adj w z → z = q ∨ z = s)
    (hql : ∀ z ∈ A, G.Adj q z → z ≠ w → ∀ t ∈ A, G.Adj z t → t = q)
    (hsl : ∀ z ∈ A, G.Adj s z → z ≠ w → ∀ t ∈ A, G.Adj z t → t = s)
    (H : ∀ B ⊂ A, (gcx K G B).Gran) : (gcx K G A).Gran := by
  classical
  set L := A.filter (fun z => z ≠ w ∧ (G.Adj q z ∨ G.Adj s z)) with hL
  have hK : ∀ a : ℕ, ∀ m : ℕ, 0 < m → m ≤ a → (m : K) ≠ 0 := fun a m hm _ => by exact_mod_cast hm.ne'
  refine gran_leaves (fun x => x = q ∨ x = s) L A (Finset.filter_subset _ _) ?_ ?_ ?_ [] (by simp)
  · intro l hl
    have hl := (Finset.mem_filter.1 hl).2.2
    rintro (rfl | rfl)
    · rcases hl with hl | hl
      · exact hl.ne rfl
      · exact h3 hl.symm
    · rcases hl with hl | hl
      · exact h3 hl
      · exact hl.ne rfl
  · intro l hl
    obtain ⟨hlA, hlw, hl | hl⟩ := Finset.mem_filter.1 hl
    · exact ⟨q, hq, Or.inl rfl, hl.symm, hql l hlA hl hlw⟩
    · exact ⟨s, hs, Or.inr rfl, hl.symm, hsl l hlA hl hlw⟩
  · intro ws hws
    have h3' : ¬ G.Adj s q := fun h => h3 h.symm
    have mq : q ∈ A \ L := by simp [hL, hq, h3']
    have ms : s ∈ (A \ L).erase q := by simp [hL, hs, h3, hqs.symm]
    have mw : w ∈ ((A \ L).erase q).erase s := by simp [hL, hw, h1.ne', h2.ne]
    have e1 := gcx_leaf (K := K) (G := G) mq (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase mw)) h1
      (by intro x hx hx'; simp [hL] at hx; tauto)
    have e2 := gcx_leaf (K := K) (G := G) ms (Finset.mem_of_mem_erase mw) h2.symm
      (by intro x hx hx'; simp [hL] at hx; tauto)
    have e3 := gcx_isolated (K := K) (G := G) mw (by
      intro x hx hx'
      simp only [Finset.mem_erase, Finset.mem_sdiff] at hx
      rcases hwn x hx.2.2.1 hx' with rfl | rfl <;> tauto)
    have e := e1.trans ((e2.trans (e3.hang s w)).hang q w)
    obtain ⟨a, b, hab⟩ := conesL_two (gcx K G (A \ L)) q s hws
    rw [hab.gran_iff]
    have e4 : Eqv ((gcx K G (A \ L)).cones s b) ((((gcx K G ((((A \ L).erase q).erase s).erase w)).addVertex w).hang s w
        |>.cones s b).hang q w) := by
      have e5 := conesL_congr e (List.replicate b s)
      rw [conesL_one _ s (by simp), conesL_one _ s (by simp), List.length_replicate] at e5
      exact e5.trans ⟨conesHang _ hqs.symm w b⟩
    have e6 := conesL_congr e4 (List.replicate a q)
    rw [conesL_one _ q (by simp), conesL_one _ q (by simp), List.length_replicate] at e6
    rw [e6.gran_iff]
    have hgr : (gcx K G ((((A \ L).erase q).erase s).erase w)).Gran := by
      refine H _ (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun h => ?_⟩)
      · simp only [Finset.mem_erase, Finset.mem_sdiff] at hx; exact hx.2.2.2.1
      · rw [← h] at hw; simp at hw
    exact gran_double (gran_star_two (gcx_free (by simp)) hgr) (hK a) (hK b) (gcx_free (by simp)) (gcx_free (by simp))
      (gcx_free (by simp)) hqs h1.ne h2.ne' hgr

theorem gcx_empty : Eqv (gcx K G ∅) pt := by
  have := gcx_eqv (K := K) (G := G) (A := ∅) (vs := []) (es := []) (by simp) (by simp) (by simp) (by
    intro e
    simp only [List.map_nil, List.not_mem_nil, Finset.notMem_empty, false_iff, not_and]
    intro _ h
    induction e with | _ a b => exact h a (by simp))
  exact this

/-- **Sufficiency.** A forest in which any two connected vertices of degree at least three have a common neighbour is
granular in characteristic zero. -/
theorem gran_forest [CharZero K] (hG : G.IsAcyclic) (A : Finset V) : Close (inside G A) → (gcx K G A).Gran := by
  induction A using Finset.strongInduction with
  | H A ih =>
  intro hc
  have hH : (inside G A).IsAcyclic := hG.anti (inside_le G A)
  have ih' : ∀ B ⊂ A, (gcx K G B).Gran := fun B hB => ih B hB (hc.mono hH (inside_mono hB.subset))
  by_cases hE : ∃ x y, (inside G A).Adj x y
  swap
  · rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · rw [gcx_empty.gran_iff]; exact gran_pt
    · exact gran_star_component hp (fun z hz h => (hE ⟨p, z, h, hp, hz⟩).elim) ih'
  obtain ⟨x0, y0, h0⟩ := hE
  have : Nonempty V := ⟨x0⟩
  have : Finite (inside G A).edgeSet := by
    refine Set.Finite.subset A.sym2.finite_toSet fun e he => ?_
    induction e with | _ a b => exact Finset.mem_coe.2 (Finset.mk_mem_sym2_iff.2 he.2)
  obtain ⟨x, y, p, hp, hm⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length (inside G A)
  have hm : Longest p := fun u v q hq => hm u v q hq
  cases p with
  | nil => have := hm _ _ h0.toWalk (by simp [h0.ne]); simp at this
  | @cons _ q _ h p =>
  have hx := fun z => end_leaf hH hp hm (z := z)
  have nl := fun z => next_leaf hH hp hm (z := z)
  cases hp' : p with
  | nil =>
    subst hp'
    refine gran_star_component h.2.2 (fun z hz hqz t ht hzt => ?_) ih'
    have hqz' : (inside G A).Adj y z := ⟨hqz, h.2.2, hz⟩
    exact nl z hqz' (by simp [hqz.ne']) ⟨hzt, hz, ht⟩
  | @cons _ r _ h2 p2 =>
  have hpp := ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hp).1
  have hxr : x ≠ r := by
    rintro rfl
    exact ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hp).2 (by rw [hp']; simp)
  by_cases hq : ∀ z ∈ A, G.Adj q z → z = x ∨ z = r
  · refine gran_pendant h.2.1 h.2.2 h2.2.2 h.1 h2.1 hxr (fun z hz hz' => hx z ⟨hz', h.2.1, hz⟩) hq
      (ih' _ (Finset.erase_ssubset h.2.1)) (ih' _ ?_)
    exact (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset h.2.1)
  -- the other end of the path
  obtain ⟨s, h3, p3, hp3⟩ : ∃ (s : V) (h3 : (inside G A).Adj y s) (p3 : (inside G A).Walk s x),
      (SimpleGraph.Walk.cons h p).reverse = SimpleGraph.Walk.cons h3 p3 := by
    cases hr : (SimpleGraph.Walk.cons h p).reverse with
    | nil => have := congrArg SimpleGraph.Walk.length hr; simp at this
    | @cons _ s _ h3 p3 => exact ⟨s, h3, p3, rfl⟩
  have hp4 : (SimpleGraph.Walk.cons h3 p3).IsPath := by rw [← hp3]; exact hp.reverse
  have hm4 : Longest (SimpleGraph.Walk.cons h3 p3) := by
    intro u v q hq; rw [← hp3]; simpa using hm u v q hq
  have hy := fun z => end_leaf hH hp4 hm4 (z := z)
  have bigq : Big (inside G A) q := by
    push Not at hq
    obtain ⟨z, hz, hz1, hz2, hz3⟩ := hq
    exact ⟨x, r, z, hxr, hz2.symm, hz3.symm, h.symm, h2, hz1, h.2.2, hz⟩
  by_cases hqs : q = s
  · subst hqs
    have hyr : y = p.snd := hH.eq_snd_of_adj_start hpp h3.symm (by simp)
    refine gran_star_component h.2.2 (fun z hz hqz t ht hzt => ?_) ih'
    have hqz' : (inside G A).Adj q z := ⟨hqz, h.2.2, hz⟩
    by_cases hzs : z ∈ p.support
    · have := hH.eq_snd_of_adj_start hpp hqz' hzs
      rw [← hyr] at this; subst this
      exact hy t ⟨hzt, hz, ht⟩
    · exact nl z hqz' hzs ⟨hzt, hz, ht⟩
  cases hp5 : p3 with
  | nil =>
    have := congrArg SimpleGraph.Walk.length hp3
    rw [hp', hp5] at this
    simp at this
  | @cons _ r' _ h4 p4 =>
  have hyr' : y ≠ r' := by
    rintro rfl
    exact ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hp4).2 (by rw [hp5]; simp)
  by_cases hs : ∀ z ∈ A, G.Adj s z → z = y ∨ z = r'
  · refine gran_pendant h3.2.1 h3.2.2 h4.2.2 h3.1 h4.1 hyr' (fun z hz hz' => hy z ⟨hz', h3.2.1, hz⟩) hs
      (ih' _ (Finset.erase_ssubset h3.2.1)) (ih' _ ?_)
    exact (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset h3.2.1)
  have bigs : Big (inside G A) s := by
    push Not at hs
    obtain ⟨z, hz, hz1, hz2, hz3⟩ := hs
    exact ⟨y, r', z, hyr', hz2.symm, hz3.symm, h3.symm, h4, hz1, h3.2.2, hz⟩
  have hreach : (inside G A).Reachable q s := ⟨p.concat h3⟩
  obtain ⟨w, w1, w2⟩ := hc q s hqs bigq bigs hreach
  refine gran_double_component h.2.2 h3.2.2 w1.2.2 hqs w1.1 w2.1 ?_ ?_ ?_ ?_ ih'
  · exact fun h' => no_triangle hH w1 w2 ⟨h', h.2.2, h3.2.2⟩
  · intro z hz hwz
    by_contra hcon
    push Not at hcon
    have bigw : Big (inside G A) w := ⟨q, s, z, hqs, hcon.1.symm, hcon.2.symm, w1.symm, w2, hwz, w1.2.2, hz⟩
    obtain ⟨w', a1, a2⟩ := hc q w w1.ne bigq bigw w1.reachable
    exact no_triangle hH a1 a2 w1
  · intro z hz hqz hzw t ht hzt
    exact side_leaf hH hp hm hqs w1 w2 h3.symm hy ⟨hqz, h.2.2, hz⟩ hzw ⟨hzt, hz, ht⟩
  · intro z hz hsz hzw t ht hzt
    exact side_leaf hH hp4 hm4 (Ne.symm hqs) w2.symm w1.symm h.symm hx ⟨hsz, h3.2.2, hz⟩ hzw ⟨hzt, hz, ht⟩

end
end Cx
end Granular
