import Granular.Certs
import Granular.PathDegree
import Granular.Necessity

/-!
# From certificates to graphs

A graph is granular if it is so after deleting any vertex, and if the weight pieces with `1 ≤ μ v ≤ deg v` for all vertices
`v` have homology in at most one degree. For such weights the leaves have weight one and become cones.
-/

namespace Granular
universe u
namespace Cx
variable {K : Type u} [Field K]

section delete
variable {V : Type*} [DecidableEq V] {R : Cx K V} {p : V}

/-- The new vertex `p` with its edges to `qs`. -/
theorem fan_big (hR : R.Free p) : ∀ {qs : List V}, p ∉ qs → ∀ {μ : V → ℤ} {k : ℤ} {z : (gr R [p] (qs.map (p, ·))).M},
    z ∈ (gr R [p] (qs.map (p, ·))).W μ k → (qs.length : ℤ) + 1 < μ p → z = 0
  | [], _, μ, k, (m, n), hz, h => by
    have h1 : m = 0 := hR.W0 hz.1 (by simp at h; omega)
    have h2 : n = 0 := hR.W0 hz.2 (by simp at h ⊢; omega)
    rw [h1, h2]; rfl
  | q :: qs, hp, μ, k, (m, n), hz, h => by
    simp only [List.mem_cons, not_or] at hp
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have h1 : m = 0 := fan_big hR hp.2 hz.1 (by omega)
    have h2 : n = 0 := fan_big hR hp.2 hz.2 (by simp [hp.1]; omega)
    rw [h1, h2]; rfl

theorem vertex_top {X : Cx K V} {μ : V → ℤ} {κ : ℤ} (hb : ∀ {k z}, z ∈ X.W μ k → z = 0) (h : X.At (μ - Pi.single p 1) κ) :
    (X.addVertex p).At μ (κ + 1) := by
  intro k hk
  rintro ⟨m, n⟩ hz dz
  obtain rfl : m = 0 := hb hz.1
  have dn : X.d n = 0 := by
    have := congrArg Prod.snd dz
    rw [addVertex_d] at this
    simpa using this
  obtain ⟨y, hy, e⟩ := h (k - 1) (by omega) n hz.2 dn
  refine ⟨(0, -y), ⟨Submodule.zero_mem _, Submodule.neg_mem _ (mem_congr hy rfl (by ring))⟩, ?_⟩
  rw [addVertex_d]
  simp [e]

theorem edge_top {X : Cx K V} {q : V} {μ : V → ℤ} {κ : ℤ} (hb : ∀ {k z}, z ∈ X.W μ k → z = 0)
    (h : X.At (μ - Pi.single p 1 - Pi.single q 1) κ) : (X.addEdge p q).At μ (κ + 1) := by
  intro k hk
  rintro ⟨m, n⟩ hz dz
  obtain rfl : m = 0 := hb hz.1
  have dn : X.d n = 0 := by
    have := congrArg Prod.snd dz
    rw [addEdge_d] at this
    simpa using this
  obtain ⟨y, hy, e⟩ := h (k - 1) (by omega) n hz.2 dn
  refine ⟨(0, -y), ⟨Submodule.zero_mem _, Submodule.neg_mem _ (mem_congr hy rfl (by ring))⟩, ?_⟩
  rw [addEdge_d]
  simp [e]

/-- If the weight at `p` is larger than the degree, then the piece comes from the graph without `p`. -/
theorem fan_top (hR : R.Free p) (H : R.Gran) : ∀ {qs : List V}, p ∉ qs → ∀ {μ : V → ℤ}, (qs.length : ℤ) < μ p →
    (gr R [p] (qs.map (p, ·))).Conc μ
  | [], _, μ, h => by
    obtain ⟨κ, hκ⟩ := H (μ - Pi.single p 1)
    exact ⟨κ + 1, vertex_top (fun hz => hR.W0 hz (by simp at h; omega)) hκ⟩
  | q :: qs, hp, μ, h => by
    simp only [List.mem_cons, not_or] at hp
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    obtain ⟨κ, hκ⟩ := fan_top hR H hp.2 (μ := μ - Pi.single p 1 - Pi.single q 1) (by simp [hp.1]; omega)
    exact ⟨κ + 1, edge_top (fun hz => fan_big hR hp.2 hz (by omega)) hκ⟩

variable {G : SimpleGraph V} {A : Finset V}

/-- A vertex and its neighbours. -/
theorem gcx_star [DecidableRel G.Adj] (hp : p ∈ A) :
    Eqv (gcx K G A) (gr (gcx K G (A.erase p)) [p] ((A.filter (G.Adj p)).toList.map (p, ·))) := by
  refine (gcx_eqv (vs := [p] ++ (A.erase p).toList) (es := (A.filter (G.Adj p)).toList.map (p, ·) ++ edgesIn G (A.erase p))
    ?_ ?_ ?_ ?_).trans (gr_nest (fun e he => ?_) _).symm
  · simp [Finset.nodup_toList]
  · intro x; by_cases h : x = p <;> simp [h, hp]
  · rw [List.map_append, List.nodup_append']
    refine ⟨?_, nodup_edgesIn _ _, ?_⟩
    · rw [List.map_map]
      refine (Finset.nodup_toList _).map_on fun x hx y hy h => ?_
      simp only [Finset.mem_toList, Finset.mem_filter] at hx hy
      rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he he'
      rw [List.map_map, List.mem_map] at he
      obtain ⟨x, -, rfl⟩ := he
      have := ((mem_edgesIn _ _).1 he').2 p (by simp)
      simp at this
  · intro e
    rw [List.map_append, List.mem_append, mem_edgesIn, List.map_map, List.mem_map]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨h1, h2⟩)
      · simp only [Finset.mem_toList, Finset.mem_filter] at hx
        refine ⟨hx.2, fun y hy => ?_⟩
        simp only [Function.comp_apply, Sym2.mem_iff] at hy
        rcases hy with rfl | rfl
        · exact hp
        · exact hx.1
      · exact ⟨h1, fun x hx => Finset.mem_of_mem_erase (h2 x hx)⟩
    · rintro ⟨h1, h2⟩
      by_cases hpe : p ∈ e
      · obtain ⟨x, rfl⟩ := hpe
        exact Or.inl ⟨x, by simp only [Finset.mem_toList, Finset.mem_filter]; exact ⟨h2 x (by simp), h1⟩, rfl⟩
      · exact Or.inr ⟨h1, fun x hx => Finset.mem_erase.2 ⟨fun h => hpe (h ▸ hx), h2 x hx⟩⟩
  · have := edgesIn_ne (G := G) (A := A.erase p) (p := p) (by simp) e he
    simp [this.1, this.2]

/-- **Reduction to the basic weights.** -/
theorem gran_of_basic [DecidableRel G.Adj] (H : ∀ p ∈ A, (gcx K G (A.erase p)).Gran)
    (H' : ∀ μ : V → ℤ, (∀ p ∈ A, 1 ≤ μ p ∧ μ p ≤ (A.filter (G.Adj p)).card) → (∀ p ∉ A, μ p = 0) → (gcx K G A).Conc μ) :
    (gcx K G A).Gran := by
  intro μ
  by_cases h0 : ∀ p ∉ A, μ p = 0
  swap
  · push Not at h0
    obtain ⟨p, hp, h⟩ := h0
    exact (gcx_free hp).conc h
  by_cases h : ∀ p ∈ A, 1 ≤ μ p ∧ μ p ≤ (A.filter (G.Adj p)).card
  · exact H' μ h h0
  push Not at h
  obtain ⟨p, hp, h⟩ := h
  rcases lt_trichotomy (μ p) 0 with h1 | h1 | h1
  · exact ⟨0, fun k _ z hz _ => ⟨0, Submodule.zero_mem _, by
      rw [map_zero]; exact (nonneg_gr nonneg_pt _ _ hz h1).symm⟩⟩
  · obtain ⟨κ, hκ⟩ := H p hp μ
    exact ⟨κ, fun k hk => (gcx_zero hp h1).2 (hκ k hk)⟩
  · rw [(gcx_star hp).conc_iff]
    refine fan_top (gcx_free (by simp)) (H p hp) ?_ ?_
    · simp
    · rw [Finset.length_toList]; exact h (by omega)

/-- Isolated vertices do not matter. -/
theorem gran_add_isolated [DecidableRel G.Adj] {B : Finset V} (hBA : B ⊆ A) (h : ∀ x ∈ A, x ∉ B → ∀ y ∈ A, ¬ G.Adj x y)
    (H : (gcx K G B).Gran) : (gcx K G A).Gran := by
  have key : ∀ D : Finset V, D ⊆ A \ B → (gcx K G (B ∪ D)).Gran := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; rwa [Finset.union_empty]
    | insert x D hx ih =>
      intro hD
      have hxA := Finset.mem_sdiff.1 (hD (Finset.mem_insert_self x D))
      have h1 := ih fun y hy => hD (Finset.mem_insert_of_mem hy)
      have hxB : x ∉ B ∪ D := by simp [hxA.2, hx]
      have e : (insert x (B ∪ D)).erase x = B ∪ D := Finset.erase_insert hxB
      rw [Finset.union_insert]
      have hsub : insert x (B ∪ D) ⊆ A := Finset.insert_subset hxA.1
        (Finset.union_subset hBA fun y hy => (Finset.mem_sdiff.1 (hD (Finset.mem_insert_of_mem hy))).1)
      have h2 := gcx_isolated (K := K) (G := G) (A := insert x (B ∪ D)) (p := x) (by simp) fun y hy => h x hxA.1 hxA.2 y (hsub hy)
      rw [e] at h2
      rw [h2.gran_iff]
      intro μ
      have hf : (gcx K G (B ∪ D)).Free x := gcx_free hxB
      by_cases h3 : 0 < μ x
      · exact fan_top (qs := []) hf h1 (by simp) (by simpa using h3)
      · by_cases h4 : μ x = 0
        · obtain ⟨κ, hκ⟩ := h1 μ
          exact ⟨κ, fun k hk => (exact_vertex_zero (nonneg_gr nonneg_pt _ _) h4).2 (hκ k hk)⟩
        · refine ⟨0, fun k _ z hz _ => ⟨0, Submodule.zero_mem _, ?_⟩⟩
          have hn : ((gcx K G (B ∪ D)).addVertex x).Nonneg := Nonneg.addVertex (nonneg_gr nonneg_pt _ _) x
          rw [map_zero]; exact (hn (v := x) hz (by omega)).symm
  have := key (A \ B) le_rfl
  rwa [Finset.union_sdiff_of_subset hBA] at this

end delete

/-! ### Leaves -/

/-- The roots `r a, …, r (a + t - 1)` followed by `ws`. -/
def acc (r : ℕ → ℕ) (a : ℕ) : ℕ → List ℕ → List ℕ
  | 0, ws => ws
  | t + 1, ws => acc r a t (r (a + t) :: ws)

/-- The vertices `a, …, a + t - 1` are leaves of weight one, with the neighbours `r a, …`. -/
theorem leaves_at {G : SimpleGraph ℕ} {r : ℕ → ℕ} {a : ℕ} : ∀ (t : ℕ) (ws : List ℕ) (μ : ℕ → ℤ) (κ : ℤ),
    (∀ i < t, r (a + i) < a ∧ G.Adj (a + i) (r (a + i)) ∧ ∀ y < a + t, G.Adj (a + i) y → y = r (a + i)) →
    (∀ i < t, μ (a + i) = 1) → (∀ w ∈ ws, w < a) →
    ((gcx K G (Finset.range a)).conesL (acc r a t ws)).At (fun v => if a ≤ v ∧ v < a + t then 0 else μ v) κ →
    ((gcx K G (Finset.range (a + t))).conesL ws).At μ (κ + t)
  | 0, ws, μ, κ, _, _, _, h => by
    have : (fun v => if a ≤ v ∧ v < a + 0 then 0 else μ v) = μ := by
      funext v; rw [ite_eq_right (by omega)]
    rw [this] at h
    simpa [acc] using h
  | t + 1, ws, μ, κ, hr, hμ, hws, h => by
    obtain ⟨h1, h2, h3⟩ := hr t (by omega)
    have e0 : (Finset.range (a + (t + 1))).erase (a + t) = Finset.range (a + t) := by ext x; simp; omega
    have e1 := gcx_leaf (K := K) (G := G) (A := Finset.range (a + (t + 1))) (p := a + t) (r := r (a + t)) (by simp)
      (by simp; omega) h2 (fun x hx => h3 x (by simpa using hx))
    rw [e0] at e1
    have hw : a + t ∉ ws := fun h => by have := hws _ h; omega
    have e2 := (conesL_congr e1 ws).trans (conesL_hang _ (a + t) (r (a + t)) hw)
    have ih := leaves_at (G := G) (r := r) (a := a) t (r (a + t) :: ws) (μ - Pi.single (a + t) 1) κ
      (fun i hi => ⟨(hr i (by omega)).1, (hr i (by omega)).2.1, fun y hy => (hr i (by omega)).2.2 y (by omega)⟩)
      (fun i hi => by rw [Pi.sub_apply, hμ i (by omega), Pi.single_eq_of_ne (by omega), sub_zero])
      (fun w hw => (List.mem_cons.1 hw).elim (fun h => h ▸ h1) (hws w)) (by
        refine (congrArg (fun ν => ((gcx K G (Finset.range a)).conesL (acc r a t (r (a + t) :: ws))).At ν κ) ?_).mp h
        funext v
        by_cases hv : v = a + t
        · subst hv; simp [hμ t (by omega)]
        · rw [Pi.sub_apply, Pi.single_eq_of_ne hv, sub_zero]
          by_cases hv' : a ≤ v ∧ v < a + t
          · rw [ite_eq_left hv', ite_eq_left (by omega)]
          · rw [ite_eq_right hv', ite_eq_right (by omega)])
    have h4 := leaf1 (X := (gcx K G (Finset.range (a + t))).conesL ws) (u := a + t) (w := r (a + t)) (μ := μ) (κ := κ + t)
      ((gcx_free (by simp)).conesL hw) (by omega) (hμ t (by omega)) ih
    intro k hk
    rw [e2.exact_iff]
    exact h4 k (by push_cast at hk; omega)

/-! ### Words of graphs -/

/-- The word of the cones `ws`, the edges `es` and the vertices `vs`. -/
def word (ws : List ℕ) (es : List (ℕ × ℕ)) (vs : List ℕ) : List Lt :=
  ws.map .C ++ (es.map (fun e => .E e.1 e.2) ++ vs.map .V)

theorem wd_word (ws : List ℕ) (es : List (ℕ × ℕ)) (vs : List ℕ) : wd K (word ws es vs) = (gr pt vs es).conesL ws := by
  have h1 : wd K (vs.map .V) = gr pt vs [] := by
    induction vs with
    | nil => rfl
    | cons v vs ih => exact congrArg (ap (.V v)) ih
  have h2 : wd K (es.map (fun e => .E e.1 e.2) ++ vs.map .V) = gr pt vs es := by
    induction es with
    | nil => exact h1
    | cons e es ih => exact congrArg (ap (.E e.1 e.2)) ih
  induction ws with
  | nil => exact h2
  | cons w ws ih => exact congrArg (ap (.C w)) ih

end Cx

/-- The graph with the adjacency bits `m` on the vertices `0, …, n - 1` of `ℕ`. -/
def gN (n m : ℕ) : SimpleGraph ℕ where
  Adj i j := i < n ∧ j < n ∧ i ≠ j ∧ (adj m i j = true ∨ adj m j i = true)
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

instance (n m : ℕ) : DecidableRel (gN n m).Adj := fun i j => inferInstanceAs (Decidable (_ ∧ _ ∧ i ≠ j ∧ _))

theorem gN_adj {n m : ℕ} (h : sym n m = true) {i j : ℕ} (hi : i < n) (hj : j < n) : (gN n m).Adj i j ↔ adj m i j = true := by
  rw [← gph_adj h ⟨i, hi⟩ ⟨j, hj⟩]
  exact ⟨fun h => ⟨fun e => h.2.2.1 (congrArg Fin.val e), h.2.2.2⟩, fun h => ⟨hi, hj, fun e => h.1 (Fin.ext e), h.2⟩⟩

/-- The graph on `Fin n` inside `ℕ`. -/
def inN (n m : ℕ) : gph n m ↪g gN n m :=
  ⟨Fin.valEmbedding, fun {i j} => ⟨fun h => ⟨fun e => h.2.2.1 (congrArg Fin.val e), h.2.2.2⟩,
    fun h => ⟨i.isLt, j.isLt, fun e => h.1 (Fin.ext e), h.2⟩⟩⟩

variable {K : Type u} [Field K]

theorem gr_iff_range (n m : ℕ) : Gr K (gph n m) ↔ (Cx.gcx K (gN n m) (Finset.range n)).Gran := by
  rw [← gran_image (inN n m)]
  have : (Finset.univ : Finset (Fin n)).map (inN n m).toEmbedding = Finset.range n := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨a, h⟩ => h ▸ a.isLt, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  rw [this]

/-- The edges on the vertices `0, …, c - 1`. -/
def isEdges (c m : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  (es.all fun e => Nat.blt e.1 e.2 && Nat.blt e.2 c && adj m e.1 e.2) && decide es.Nodup &&
  pairs c fun i j => !adj m i j || es.contains (i, j)

theorem edges_eqv {n m c : ℕ} (hs : sym n m = true) (hc : c ≤ n) {es : List (ℕ × ℕ)} (h : isEdges c m es = true) :
    Cx.Eqv (Cx.gcx K (gN n m) (Finset.range c)) (Cx.gr Cx.pt (List.range c) es) := by
  simp only [isEdges, Bool.and_eq_true, List.all_eq_true, Cx.blt_iff, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine Cx.gcx_eqv List.nodup_range (by simp) ?_ fun e => ?_
  · refine List.Nodup.map_on (fun x hx y hy h => ?_) h2
    have hx := h1 x hx; have hy := h1 y hy
    rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Prod.ext a b
    · omega
  · rw [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      have h := h1 e he
      refine ⟨(gN_adj hs (by omega) (by omega)).2 h.2, fun x hx => ?_⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rw [Finset.mem_range] <;> omega
    · rintro ⟨he, hx⟩
      induction e with
      | _ a b =>
        have ha := Finset.mem_range.1 (hx a (by simp))
        have hb := Finset.mem_range.1 (hx b (by simp))
        have he : (gN n m).Adj a b := he
        have key : ∀ {i j : ℕ}, i < j → j < c → (gN n m).Adj i j → (i, j) ∈ es := fun {i j} hij hj h => by
          have := pairs_spec h3 hij hj
          rw [(gN_adj hs (by omega) (by omega)).1 h] at this
          simpa using this
        rcases lt_or_gt_of_ne he.ne with h | h
        · exact ⟨(a, b), key h hb he, rfl⟩
        · exact ⟨(b, a), key h ha he.symm, Sym2.eq_swap⟩

end Granular
