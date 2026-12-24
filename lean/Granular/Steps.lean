import Granular.Reduce

/-!
# Legs and arcs of graphs

`LegEnd.gr_iff` and `Run.gr_iff`: shortening a leg of length at least two and shortening an arc with four inner vertices do not
change whether the graph is granular.
-/

namespace Granular
universe u v
variable {K : Type u} [Field K] {V : Type v} [DecidableEq V] {G : SimpleGraph V}

namespace Cx

/-- Adding the vertices `ps` and the edges `es` to the graph on `S`. -/
theorem gcx_nest {H : SimpleGraph V} {S A : Finset V} {ps : List V} {es : List (V × V)} (hn : ps.Nodup) (hS : ∀ p ∈ ps, p ∉ S)
    (hA : ∀ x, x ∈ A ↔ x ∈ ps ∨ x ∈ S) (he : (es.map fun e => s(e.1, e.2)).Nodup)
    (hes : ∀ e ∈ es, ∃ x ∈ s(e.1, e.2), x ∉ S)
    (hH : ∀ a b, a ∈ A → b ∈ A → (H.Adj a b ↔ s(a, b) ∈ (es.map fun e => s(e.1, e.2)) ∨ G.Adj a b ∧ a ∈ S ∧ b ∈ S))
    (heA : ∀ e ∈ es, e.1 ∈ A ∧ e.2 ∈ A) : Eqv (gcx K H A) (gr (gcx K G S) ps es) := by
  refine (gcx_eqv (vs := ps ++ S.toList) (es := es ++ edgesIn G S) ?_ ?_ ?_ ?_).trans (gr_nest (fun e he => ?_) _).symm
  · rw [List.nodup_append']
    exact ⟨hn, Finset.nodup_toList _, fun x hx hx' => hS x hx (Finset.mem_toList.1 hx')⟩
  · intro x; rw [List.mem_append, Finset.mem_toList, hA]
  · rw [List.map_append, List.nodup_append']
    refine ⟨he, nodup_edgesIn _ _, fun e h1 h2 => ?_⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h1
    obtain ⟨x, hx, hxS⟩ := hes f hf
    exact hxS (((mem_edgesIn _ _).1 h2).2 x hx)
  · intro e
    rw [List.map_append, List.mem_append, mem_edgesIn]
    induction e with
    | _ a b =>
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · obtain ⟨f, hf, e⟩ := List.mem_map.1 h
          have hfA := heA f hf
          have hab : a ∈ A ∧ b ∈ A := by
            rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1 ▸ hfA.1, h2 ▸ hfA.2⟩
            · exact ⟨h2 ▸ hfA.2, h1 ▸ hfA.1⟩
          refine ⟨(hH a b hab.1 hab.2).2 (Or.inl h), fun x hx => ?_⟩
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          exacts [hab.1, hab.2]
        · have ha := h2 a (by simp)
          have hb := h2 b (by simp)
          refine ⟨(hH a b ((hA a).2 (Or.inr ha)) ((hA b).2 (Or.inr hb))).2 (Or.inr ⟨h1, ha, hb⟩), fun x hx => ?_⟩
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          exacts [(hA _).2 (Or.inr ha), (hA _).2 (Or.inr hb)]
      · rintro ⟨h1, h2⟩
        refine ((hH a b (h2 a (by simp)) (h2 b (by simp))).1 h1).imp_right fun h => ⟨h.1, fun x hx => ?_⟩
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        exacts [h.2.1, h.2.2]
  · exact ⟨fun h1 => (edgesIn_ne (hS _ h1) e he).1 rfl, fun h1 => (edgesIn_ne (hS _ h1) e he).2 rfl⟩

end Cx

section steps
variable [Fintype V]

theorem gr_del {x : V} : Gr K (del G x) ↔ (Cx.gcx K G (Finset.univ.erase x)).Gran := by
  refine (gran_image (SimpleGraph.Embedding.comap (Function.Embedding.subtype (· ≠ x)) G : del G x ↪g G)).symm.trans ?_
  have : (Finset.univ : Finset {v // v ≠ x}).map
      (SimpleGraph.Embedding.comap (Function.Embedding.subtype (· ≠ x)) G : del G x ↪g G).toEmbedding = Finset.univ.erase x := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun ⟨a, h⟩ => h ▸ a.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩
  rw [this]

/-- **Legs.** -/
theorem LegEnd.gr_iff {x z w : V} (h : LegEnd G x z w) : Gr K G ↔ Gr K (del G x) := by
  rw [gr_del]
  refine ⟨Cx.gran_subset (Finset.subset_univ _), fun H => ?_⟩
  exact Cx.gran_pendant (Finset.mem_univ x) (Finset.mem_univ z) (Finset.mem_univ w) h.xz h.zw h.ne (fun y _ => h.hx y)
    (fun y _ => h.hz y) H (Cx.gran_subset (Finset.erase_subset _ _) H)

namespace Run
variable {p₀ p₁ p₂ p₃ p₄ p₅ : V} (h : Run G p₀ p₁ p₂ p₃ p₄ p₅)
include h

/-- The vertices outside of the run. -/
abbrev out (p₁ p₂ p₃ p₄ : V) : Finset V := Finset.univ.filter (· ∉ [p₁, p₂, p₃, p₄])

omit h in
theorem mem_out {v : V} : v ∈ out p₁ p₂ p₃ p₄ ↔ v ∉ [p₁, p₂, p₃, p₄] := by simp [out]

omit [Fintype V] in
/-- The edges at the run. -/
theorem adj_iff (a b : V) : G.Adj a b ↔ s(a, b) ∈ [s(p₀, p₁), s(p₁, p₂), s(p₂, p₃), s(p₃, p₄), s(p₄, p₅)] ∨
    G.Adj a b ∧ a ∉ [p₁, p₂, p₃, p₄] ∧ b ∉ [p₁, p₂, p₃, p₄] := by
  have key : ∀ a b, G.Adj a b → a ∈ [p₁, p₂, p₃, p₄] → s(a, b) ∈ [s(p₀, p₁), s(p₁, p₂), s(p₂, p₃), s(p₃, p₄), s(p₄, p₅)] := by
    intro a b hab ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · rcases h.h₁ b hab with rfl | rfl <;> simp [Sym2.eq_swap]
    · rcases h.h₂ b hab with rfl | rfl <;> simp [Sym2.eq_swap]
    · rcases h.h₃ b hab with rfl | rfl <;> simp [Sym2.eq_swap]
    · rcases h.h₄ b hab with rfl | rfl <;> simp [Sym2.eq_swap]
  constructor
  · intro hab
    by_cases ha : a ∈ [p₁, p₂, p₃, p₄]
    · exact Or.inl (key a b hab ha)
    · by_cases hb : b ∈ [p₁, p₂, p₃, p₄]
      · left; rw [Sym2.eq_swap (a := a)]; exact key b a hab.symm hb
      · exact Or.inr ⟨hab, ha, hb⟩
  · rintro (h' | h')
    · have adj : ∀ {c d}, G.Adj c d → s(a, b) = s(c, d) → G.Adj a b := by
        intro c d hcd e
        rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hcd, hcd.symm]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with e | e | e | e | e
      exacts [adj h.a₀ e, adj h.a₁ e, adj h.a₂ e, adj h.a₃ e, adj h.a₄ e]
    · exact h'.1

omit [DecidableEq V] [Fintype V] in
theorem facts : (p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₀ ≠ p₃ ∧ p₀ ≠ p₄) ∧ (p₅ ≠ p₁ ∧ p₅ ≠ p₂ ∧ p₅ ≠ p₃ ∧ p₅ ≠ p₄) ∧
    (p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄) ∧ (p₂ ≠ p₃ ∧ p₂ ≠ p₄) ∧ p₃ ≠ p₄ := by
  have h1 := h.nd; have h2 := h.n₀; have h3 := h.n₅
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_iff] at h1 h2 h3
  tauto

/-- The whole graph. -/
theorem eqv_four : Cx.Eqv (Cx.gcx K G Finset.univ)
    (Cx.gr (Cx.gcx K G (out p₁ p₂ p₃ p₄)) [p₁, p₂, p₃, p₄] (Cx.pathE p₀ [p₁, p₂, p₃, p₄] p₅)) := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c2, c3, c4⟩, ⟨d3, d4⟩, e4⟩ := h.facts
  refine Cx.gcx_nest h.nd (fun p hp => by simp only [Finset.mem_filter, not_and, not_not]; exact fun _ => hp) (fun x => ?_) ?_ ?_
    (fun a b _ _ => ?_) (fun e _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  · simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]; exact em _
  · simp only [Cx.pathE, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Sym2.eq_iff,
      List.nodup_nil, and_true, not_false_iff]
    grind
  · simp only [Cx.pathE, List.forall_mem_cons, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, Finset.mem_filter, Finset.mem_univ,
      true_and, not_not]
    simp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.adj_iff a b

omit [Fintype V] in
/-- The edges of the graph with three inner vertices. -/
theorem contract_adj (u v : {x // x ≠ p₄}) : (contract G p₄ p₃ p₅).Adj u v ↔
    s(u.1, v.1) ∈ [s(p₀, p₁), s(p₁, p₂), s(p₂, p₃), s(p₃, p₅)] ∨
      G.Adj u v ∧ u.1 ∉ [p₁, p₂, p₃, p₄] ∧ v.1 ∉ [p₁, p₂, p₃, p₄] := by
  constructor
  · rintro ⟨-, h1 | h1⟩
    · rcases (h.adj_iff u v).1 h1 with h2 | h2
      · left
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2 ⊢
        rcases h2 with h2 | h2 | h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
        · rcases Sym2.eq_iff.1 h2 with ⟨-, h3⟩ | ⟨h3, -⟩
          exacts [(v.2 h3).elim, (u.2 h3).elim]
        · rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨-, h3⟩
          exacts [(u.2 h3).elim, (v.2 h3).elim]
      · exact Or.inr h2
    · left; rw [h1]; simp
  · have mk : G.Adj u v → (contract G p₄ p₃ p₅).Adj u v := fun h1 => ⟨fun e => h1.ne (congrArg Subtype.val e), Or.inl h1⟩
    rintro (h1 | h1)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h1 | h1 | h1 | h1
      · exact mk ((h.adj_iff u v).2 (Or.inl (by rw [h1]; simp)))
      · exact mk ((h.adj_iff u v).2 (Or.inl (by rw [h1]; simp)))
      · exact mk ((h.adj_iff u v).2 (Or.inl (by rw [h1]; simp)))
      · refine ⟨fun e => ?_, Or.inr h1⟩
        rw [e] at h1
        rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        exacts [h.ne₅₃ (h3.symm.trans h2), h.ne₅₃ (h2.symm.trans h3)]
    · exact mk h1.1

/-- The graph with three inner vertices, where the inner vertices get the names `x`, `y`, `z`. -/
theorem gr_contract {x y z : V} (hx : x ∈ [p₁, p₂, p₃, p₄]) (hy : y ∈ [p₁, p₂, p₃, p₄]) (hz : z ∈ [p₁, p₂, p₃, p₄])
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Gr K (contract G p₄ p₃ p₅) ↔
      (Cx.gr (Cx.gcx K G (out p₁ p₂ p₃ p₄)) [x, y, z] (Cx.pathE p₀ [x, y, z] p₅)).Gran := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c2, c3, c4⟩, ⟨d3, d4⟩, e4⟩ := h.facts
  let F : V → V := fun v => if v = p₁ then x else if v = p₂ then y else if v = p₃ then z else v
  have F1 : F p₁ = x := by simp [F]
  have F2 : F p₂ = y := by simp [F, c2.symm]
  have F3 : F p₃ = z := by simp [F, c3.symm, d3.symm]
  have F0 : ∀ v, v ∉ [p₁, p₂, p₃, p₄] → F v = v := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    simp [F, hv.1, hv.2.1, hv.2.2.1]
  have cases : ∀ v : {v // v ≠ p₄}, v.1 = p₁ ∨ v.1 = p₂ ∨ v.1 = p₃ ∨ v.1 ∉ [p₁, p₂, p₃, p₄] := by
    intro v
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    have := v.2; tauto
  have hF : Function.Injective fun v : {v // v ≠ p₄} => F v.1 := by
    intro u v huv
    refine Subtype.ext ?_
    simp only at huv
    have ne : ∀ {t w : V}, t ∈ [p₁, p₂, p₃, p₄] → w ∉ [p₁, p₂, p₃, p₄] → t ≠ w := fun ht hw e => hw (e ▸ ht)
    rcases cases u with hu | hu | hu | hu <;> rcases cases v with hv | hv | hv | hv
    all_goals first
      | exact hu.trans hv.symm
      | (rw [F0 _ hu, F0 _ hv] at huv; exact huv)
      | (exfalso
         first
          | rw [hu, hv] at huv
          | rw [hu, F0 _ hv] at huv
          | rw [hv, F0 _ hu] at huv
         first
          | exact ne (by simpa only [F1, F2, F3] using ‹_›) hv (by simpa only [F1, F2, F3] using huv)
          | (simp only [F1, F2, F3] at huv
             first
              | exact hxy huv | exact hxy huv.symm | exact hxz huv | exact hxz huv.symm | exact hyz huv | exact hyz huv.symm
              | exact ne hx hv huv | exact ne hy hv huv
              | exact ne hx hu huv.symm | exact ne hy hu huv.symm | exact ne hz hu huv.symm))
  let f : {v // v ≠ p₄} ↪ V := ⟨fun v => F v.1, hF⟩
  have o₀ := h.n₀
  have o₅ := h.n₅
  have ne4 : ∀ v, v ∉ [p₁, p₂, p₃, p₄] → v ≠ p₄ := fun v hv e => hv (by simp [e])
  have nx : ∀ v, v ∉ [p₁, p₂, p₃, p₄] → v ≠ x ∧ v ≠ y ∧ v ≠ z := fun v hv =>
    ⟨fun e => hv (e ▸ hx), fun e => hv (e ▸ hy), fun e => hv (e ▸ hz)⟩
  have hA : ∀ v, v ∈ Finset.univ.map (SimpleGraph.Embedding.map f (contract G p₄ p₃ p₅)).toEmbedding ↔
      v ∈ [x, y, z] ∨ v ∈ out p₁ p₂ p₃ p₄ := by
    intro v
    rw [mem_out, Finset.mem_map]
    constructor
    · rintro ⟨u, -, rfl⟩
      change F u.1 ∈ _ ∨ F u.1 ∉ _
      rcases cases u with hu | hu | hu | hu
      · left; rw [hu, F1]; simp
      · left; rw [hu, F2]; simp
      · left; rw [hu, F3]; simp
      · right; rw [F0 _ hu]; exact hu
    · rintro (hv | hv)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨⟨p₁, c4⟩, Finset.mem_univ _, F1⟩
        · exact ⟨⟨p₂, d4⟩, Finset.mem_univ _, F2⟩
        · exact ⟨⟨p₃, e4⟩, Finset.mem_univ _, F3⟩
      · exact ⟨⟨v, ne4 v hv⟩, Finset.mem_univ _, F0 _ hv⟩
  rw [← gran_image (SimpleGraph.Embedding.map f (contract G p₄ p₃ p₅))]
  refine (Cx.gcx_nest (G := G) (S := out p₁ p₂ p₃ p₄) (ps := [x, y, z]) (es := Cx.pathE p₀ [x, y, z] p₅) (by simp [hxy, hxz, hyz])
    ?_ (fun v => ?_) ?_ ?_ (fun a b _ _ => ?_) ?_).gran_iff
  · simp only [List.forall_mem_cons, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact ⟨hx, hy, hz, by simp⟩
  · exact hA v
  · simp only [Cx.pathE, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Sym2.eq_iff,
      List.nodup_nil, and_true, not_false_iff]
    have := nx p₀ o₀; have := nx p₅ o₅
    grind
  · simp only [Cx.pathE, List.forall_mem_cons, mem_out, not_not]
    exact ⟨⟨x, by simp, hx⟩, ⟨x, by simp, hx⟩, ⟨y, by simp, hy⟩, ⟨z, by simp, hz⟩, by simp⟩
  · rw [mem_out, mem_out]
    constructor
    · intro hab
      obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 hab
      rcases (h.contract_adj u v).1 huv with h1 | ⟨h1, h2, h3⟩
      · left
        change Sym2.map F s(u.1, v.1) ∈ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with h1 | h1 | h1 | h1 <;> rw [h1, Sym2.map_mk] <;> simp [Cx.pathE, F0 _ o₀, F0 _ o₅, F1, F2, F3]
      · right
        have e1 : f u = u.1 := F0 _ h2
        have e2 : f v = v.1 := F0 _ h3
        rw [e1, e2]; exact ⟨h1, h2, h3⟩
    · have adj : ∀ {c d : V} (hc : c ≠ p₄) (hd : d ≠ p₄), (contract G p₄ p₃ p₅).Adj ⟨c, hc⟩ ⟨d, hd⟩ → s(a, b) = s(F c, F d) →
          ((contract G p₄ p₃ p₅).map f).Adj a b := by
        intro c d hc hd hcd e
        have := (SimpleGraph.map_adj f (contract G p₄ p₃ p₅) (f ⟨c, hc⟩) (f ⟨d, hd⟩)).2 ⟨_, _, hcd, rfl, rfl⟩
        rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [this, this.symm]
      rintro (h1 | ⟨h1, h2, h3⟩)
      · simp only [Cx.pathE, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with h1 | h1 | h1 | h1
        · exact adj a4 c4 ((h.contract_adj _ _).2 (Or.inl (by simp))) (by rw [h1, F0 _ o₀, F1])
        · exact adj c4 d4 ((h.contract_adj _ _).2 (Or.inl (by simp))) (by rw [h1, F1, F2])
        · exact adj d4 e4 ((h.contract_adj _ _).2 (Or.inl (by simp))) (by rw [h1, F2, F3])
        · exact adj e4 b4 ((h.contract_adj _ _).2 (Or.inl (by simp))) (by rw [h1, F3, F0 _ o₅])
      · exact adj (ne4 a h2) (ne4 b h3) ((h.contract_adj _ _).2 (Or.inr ⟨h1, h2, h3⟩)) (by rw [F0 _ h2, F0 _ h3])
  · simp only [Cx.pathE, List.forall_mem_cons, hA, mem_out]
    exact ⟨⟨Or.inr o₀, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, Or.inr o₅⟩, by simp⟩

/-- The graph without `p₃` and `p₄`. -/
theorem eqv_two : Cx.Eqv (Cx.gcx K G (Finset.univ.filter (· ∉ [p₃, p₄])))
    (Cx.gr (Cx.gcx K G (out p₁ p₂ p₃ p₄)) [p₁, p₂] [(p₀, p₁), (p₁, p₂)]) := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c2, c3, c4⟩, ⟨d3, d4⟩, e4⟩ := h.facts
  have hA : ∀ v, v ∈ Finset.univ.filter (· ∉ [p₃, p₄]) ↔ v ∈ [p₁, p₂] ∨ v ∈ out p₁ p₂ p₃ p₄ := by
    intro v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, List.not_mem_nil, or_false]
    grind
  refine Cx.gcx_nest (by simp [c2]) (by simp) hA (by simp; grind) ?_ (fun a b ha hb => ?_) ?_
  · simp only [List.forall_mem_cons, mem_out, not_not]
    exact ⟨⟨p₁, by simp, by simp⟩, ⟨p₁, by simp, by simp⟩, by simp⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
    have e : G.Adj a b ∧ a ∈ out p₁ p₂ p₃ p₄ ∧ b ∈ out p₁ p₂ p₃ p₄ ↔ G.Adj a b ∧ a ∉ [p₁, p₂, p₃, p₄] ∧ b ∉ [p₁, p₂, p₃, p₄] := by
      rw [mem_out, mem_out]
    rw [e, h.adj_iff a b]
    have e' : (s(a, b) ∈ [s(p₀, p₁), s(p₁, p₂), s(p₂, p₃), s(p₃, p₄), s(p₄, p₅)] ∨
        G.Adj a b ∧ a ∉ [p₁, p₂, p₃, p₄] ∧ b ∉ [p₁, p₂, p₃, p₄]) ∧ a ∉ [p₁, p₂, p₃, p₄] ∧ b ∉ [p₁, p₂, p₃, p₄] ↔
        G.Adj a b ∧ a ∉ [p₁, p₂, p₃, p₄] ∧ b ∉ [p₁, p₂, p₃, p₄] := by
      rw [← h.adj_iff a b]
    rw [e']
    refine or_congr_left ?_
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff]
    grind
  · simp only [List.forall_mem_cons, hA, mem_out]
    exact ⟨⟨Or.inr h.n₀, by simp⟩, ⟨by simp, by simp⟩, by simp⟩

/-- **Arcs.** -/
theorem gr_iff : Gr K G ↔ Gr K (contract G p₄ p₃ p₅) := by
  have hf := h.facts
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c2, c3, c4⟩, ⟨d3, d4⟩, e4⟩ := h.facts
  have fr : ∀ p ∈ [p₁, p₂, p₃, p₄], (Cx.gcx K G (out p₁ p₂ p₃ p₄)).Free p := fun p hp =>
    Cx.gcx_free (by simp only [Finset.mem_filter, not_and, not_not]; exact fun _ => hp)
  rw [Gr, (h.eqv_four (K := K)).gran_iff]
  constructor
  · intro H
    rw [h.gr_contract (x := p₁) (y := p₂) (z := p₃) (by simp) (by simp) (by simp) c2 c3 d3]
    refine Cx.gran_three (fr p₃ (by simp)) (fr p₄ (by simp)) hf ?_ H
    exact h.eqv_two.gran_iff.1 (Cx.gran_subset (Finset.subset_univ _) (h.eqv_four.gran_iff.2 H))
  · intro H
    refine Cx.gran_four (Cx.nonneg_gr Cx.nonneg_pt _ _) (fr p₁ (by simp)) (fr p₂ (by simp)) (fr p₃ (by simp)) (fr p₄ (by simp)) ?_
      ((h.gr_contract (by simp) (by simp) (by simp) c2 c3 d3).1 H) ((h.gr_contract (by simp) (by simp) (by simp) c2 c4 d4).1 H)
      ((h.gr_contract (by simp) (by simp) (by simp) c3 c4 e4).1 H)
    by_cases e : p₀ = p₅
    · right; refine ⟨e, ?_⟩; simp; tauto
    · left; simp; tauto

end Run
end steps
end Granular
