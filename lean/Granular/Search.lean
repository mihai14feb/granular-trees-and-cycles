import Granular.Concrete
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# A finite search inside a connected graph

Let `G` be a connected graph without long legs (`LegEnd`) and long runs of vertices of degree two (`Run`). The checker
`table` proves for a list of concrete graphs that none of them is an induced subgraph of `G`, if this is known for the
forbidden graphs and `G` is not one of the graphs in the list `base`. For every concrete graph `H` in the table, a
decision tree lists the possible neighbourhoods in `H` of one more vertex of `G`.
-/

namespace Granular
universe v
variable {V : Type v}

/-- The leaf `x` hangs at the vertex `z` of degree two, whose other neighbour is `w`. -/
structure LegEnd (G : SimpleGraph V) (x z w : V) : Prop where
  xz : G.Adj x z
  zw : G.Adj z w
  ne : x ≠ w
  hx : ∀ y, G.Adj x y → y = z
  hz : ∀ y, G.Adj z y → y = x ∨ y = w

/-- The four different vertices `p₁`, `p₂`, `p₃`, `p₄` of degree two form a path between `p₀` and `p₅`; here `p₀ = p₅` is
allowed. -/
structure Run (G : SimpleGraph V) (p₀ p₁ p₂ p₃ p₄ p₅ : V) : Prop where
  a₀ : G.Adj p₀ p₁
  a₁ : G.Adj p₁ p₂
  a₂ : G.Adj p₂ p₃
  a₃ : G.Adj p₃ p₄
  a₄ : G.Adj p₄ p₅
  h₁ : ∀ y, G.Adj p₁ y → y = p₀ ∨ y = p₂
  h₂ : ∀ y, G.Adj p₂ y → y = p₁ ∨ y = p₃
  h₃ : ∀ y, G.Adj p₃ y → y = p₂ ∨ y = p₄
  h₄ : ∀ y, G.Adj p₄ y → y = p₃ ∨ y = p₅
  nd : [p₁, p₂, p₃, p₄].Nodup
  n₀ : p₀ ∉ [p₁, p₂, p₃, p₄]
  n₅ : p₅ ∉ [p₁, p₂, p₃, p₄]

/-- A decision tree for the neighbours of a new vertex. `ask b s t` asks if vertex `b` is a neighbour; `s` is for no and
`t` for yes. `hit i e` is a copy of the known graph number `i`, where the digits of `e` are the images of its vertices and `n`
stands for the new vertex. `none` says that no vertex of the set in question is a neighbour. -/
inductive Tr
  | ask (b : ℕ) (s t : Tr)
  | hit (i e : ℕ)
  | none

/-- The adjacency of `a` and `b` is known to be `c`. Here `n` is the new vertex, `y` and `o` are the sets of its known neighbours
and non-neighbours. -/
def seen (n m y o a b : ℕ) (c : Bool) : Bool :=
  bif Nat.beq a n then (bif c then y.testBit b else o.testBit b) else
  bif Nat.beq b n then (bif c then y.testBit a else o.testBit a) else c == adj m a b

/-- The checker for decision trees. -/
def Tr.ok (known : List (ℕ × ℕ)) (n m viol : ℕ) : Tr → ℕ → ℕ → Bool
  | .none, _, o => Nat.beq (viol &&& o) viol
  | .ask b s t, y, o => Nat.blt b n && s.ok known n m viol y (o ||| 2 ^ b) && t.ok known n m viol (y ||| 2 ^ b) o
  | .hit i e, y, o => let q := known.getD i (0, 0)
    Nat.blt i known.length && ((List.range q.1).all fun i => Nat.ble (dig e i) n) &&
    pairs q.1 fun i j => !Nat.beq (dig e i) (dig e j) && seen n m y o (dig e i) (dig e j) (adj q.2 i j)

/-- Why there is one more vertex: a long leg, a long run, or nothing in particular. -/
inductive Why
  | leg (x z w : ℕ)
  | run (p₀ p₁ p₂ p₃ p₄ p₅ : ℕ)
  | free

/-- A line of the table: the graph with `n` vertices and bits `m`. -/
structure Entry where
  n : ℕ
  m : ℕ
  why : Why
  t : Tr

/-- All neighbours of `x` lie in `l`. -/
def only (n m x : ℕ) (l : List ℕ) : Bool := (List.range n).all fun y => !adj m x y || l.contains y

def Why.set (n : ℕ) : Why → ℕ
  | .leg x z _ => 2 ^ x ||| 2 ^ z
  | .run _ a b c d _ => 2 ^ a ||| 2 ^ b ||| 2 ^ c ||| 2 ^ d
  | .free => 2 ^ n - 1

def Why.ok (base : List (ℕ × ℕ)) (n m : ℕ) : Why → Bool
  | .leg x z w => [x, z, w].all (Nat.blt · n) && adj m x z && adj m z w && !Nat.beq x w && only n m x [z] && only n m z [x, w]
  | .run o a b c d e => [o, a, b, c, d, e].all (Nat.blt · n) && adj m o a && adj m a b && adj m b c && adj m c d && adj m d e &&
      only n m a [o, b] && only n m b [a, c] && only n m c [b, d] && only n m d [c, e] &&
      decide [a, b, c, d].Nodup && !(List.contains [a, b, c, d] o) && !(List.contains [a, b, c, d] e)
  | .free => Nat.blt 0 n && base.contains (n, m)

/-- The checker for the table. -/
def table (base : List (ℕ × ℕ)) : List Entry → List (ℕ × ℕ) → Bool
  | [], _ => true
  | E :: Es, known => sym E.n E.m && E.why.ok base E.n E.m && E.t.ok known E.n E.m (E.why.set E.n) 0 0 &&
      table base Es (known ++ [(E.n, E.m)])

/-- The graphs in a part of the table. -/
def codes (Es : List Entry) : List (ℕ × ℕ) := Es.map fun E => (E.n, E.m)

variable {G : SimpleGraph V}

theorem beq_no {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact (h (Nat.eq_of_beq_eq_true e)).elim

theorem tr_sound {known : List (ℕ × ℕ)} {n m viol : ℕ} (hk : ∀ q ∈ known, sym q.1 q.2 = true ∧ ¬ Has G q.1 q.2)
    {f : ℕ → V} (hf : Emb G n m f) {v : V} (hv : ∀ i < n, f i ≠ v) : ∀ (t : Tr) (y o : ℕ), t.ok known n m viol y o = true →
    (∀ b < n, y.testBit b = true → G.Adj v (f b)) → (∀ b < n, o.testBit b = true → ¬ G.Adj v (f b)) →
    ∀ b < n, viol.testBit b = true → ¬ G.Adj v (f b)
  | .none, y, o, h, _, ho, b, hb, hv => by
    refine ho b hb ?_
    have : viol &&& o = viol := by simpa [Tr.ok] using h
    rw [← this, Nat.testBit_and, Bool.and_eq_true] at hv; exact hv.2
  | .ask c s t, y, o, h, hy, ho, b, hb, hv' => by
    simp only [Tr.ok, Bool.and_eq_true] at h
    have key : ∀ x d : ℕ, (x ||| 2 ^ c).testBit d = true → x.testBit d = true ∨ d = c := by
      intro x d hd
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hd
      exact hd.imp id fun e => by simpa using (of_decide_eq_true e).symm
    by_cases hc : G.Adj v (f c)
    · exact tr_sound hk hf hv t _ _ h.2 (fun d hd e => (key y d e).elim (hy d hd) (fun e => e ▸ hc)) ho b hb hv'
    · exact tr_sound hk hf hv s _ _ h.1.2 hy (fun d hd e => (key o d e).elim (ho d hd) (fun e => e ▸ hc)) b hb hv'
  | .hit i e, y, o, h, hy, ho, b, _, _ => by
    simp only [Tr.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1 : i < known.length := by simpa [Nat.blt_eq] using h1
    have hq : known.getD i (0, 0) ∈ known := by 
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; exact List.getElem_mem h1
    refine ((hk _ hq).2 ⟨fun j => if dig e j = n then v else f (dig e j), Emb.mk' (hk _ hq).1 fun i' j hij hj => ?_⟩).elim
    have h4 := pairs_spec h3 hij hj
    have li := Nat.le_of_ble_eq_true (h2 i' (hij.trans hj))
    have lj := Nat.le_of_ble_eq_true (h2 j hj)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
    generalize dig e i' = a at *
    generalize dig e j = c at *
    generalize adj (known.getD i (0, 0)).2 i' j = w at *
    obtain ⟨h4, h5⟩ := h4
    have hac : a ≠ c := fun e => by rw [e, Nat.beq_refl] at h4; exact Bool.noConfusion h4
    by_cases ha : a = n
    · subst ha
      have hc : c < a := by omega
      rw [ite_eq_left rfl, ite_eq_right hac.symm]
      refine ⟨(hv c hc).symm, ?_⟩
      simp only [seen, Nat.beq_refl, Bool.cond_true] at h5
      cases w
      · simpa using ho c hc h5
      · simpa using hy c hc h5
    · have ha' : a < n := by omega
      have hb : Nat.beq a n = false := beq_no ha
      rw [ite_eq_right ha]
      by_cases hc : c = n
      · subst hc
        rw [ite_eq_left rfl]
        refine ⟨hv a ha', ?_⟩
        simp only [seen, hb, Nat.beq_refl, Bool.cond_true, Bool.cond_false] at h5
        rw [G.adj_comm]
        cases w
        · simpa using ho a ha' h5
        · simpa using hy a ha' h5
      · have hc' : c < n := by omega
        have hb' : Nat.beq c n = false := beq_no hc
        rw [ite_eq_right hc]
        refine ⟨fun e => hac (hf.inj a ha' c hc' e), ?_⟩
        simp only [seen, hb, hb', Bool.cond_false, beq_iff_eq] at h5
        rw [hf.adj a ha' c hc', h5]

/-- A connected graph that contains the graph with the bits `m`, and more, has a further vertex adjacent to it. -/
theorem outside (hG : G.Preconnected) {n m : ℕ} {f : ℕ → V} (hn : 0 < n) (_ : Emb G n m f) (h : ∃ v, ∀ i < n, f i ≠ v) :
    ∃ v, (∀ i < n, f i ≠ v) ∧ ∃ i < n, G.Adj v (f i) := by
  obtain ⟨v, hv⟩ := h
  by_contra hc
  push Not at hc
  obtain ⟨p⟩ := hG v (f 0)
  have : ∀ {u w : V}, G.Walk u w → (∀ i < n, f i ≠ u) → ∀ i < n, f i ≠ w := by
    intro u w p
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun hu => ih fun i hi e' => hc _ hu i hi (e' ▸ e)
  exact this p hv 0 hn rfl

theorem all_lt {l : List ℕ} {n : ℕ} (h : l.all (Nat.blt · n) = true) : ∀ x ∈ l, x < n := fun x hx => by
  simpa [Nat.blt_eq] using List.all_eq_true.1 h x hx

theorem only_spec {n m x y : ℕ} {l : List ℕ} (h : only n m x l = true) (hy : y < n) (hxy : adj m x y = true) : y ∈ l := by
  have := List.all_eq_true.1 h y (List.mem_range.2 hy)
  simpa [hxy] using this

/-- A vertex with no neighbour outside has only the listed neighbours. -/
theorem inside_nbrs {n m : ℕ} {f : ℕ → V} (hf : Emb G n m f) {x : ℕ} (hx : x < n) {l : List ℕ} (hl : only n m x l = true)
    (hv : ∀ v, (∀ i < n, f i ≠ v) → ¬ G.Adj v (f x)) {y : V} (hy : G.Adj (f x) y) : ∃ j ∈ l, y = f j := by
  by_cases hy' : ∀ i < n, f i ≠ y
  · exact (hv y hy' hy.symm).elim
  · push Not at hy'
    obtain ⟨j, hj, rfl⟩ := hy'
    exact ⟨j, only_spec hl hj ((hf.adj x hx j hj).1 hy), rfl⟩

theorem inside_two {n m : ℕ} {f : ℕ → V} (hf : Emb G n m f) {x : ℕ} (hx : x < n) {p q : ℕ} (hl : only n m x [p, q] = true)
    (hv : ∀ v, (∀ i < n, f i ≠ v) → ¬ G.Adj v (f x)) (y : V) (hy : G.Adj (f x) y) : y = f p ∨ y = f q := by
  obtain ⟨j, hj, rfl⟩ := inside_nbrs hf hx hl hv hy
  rcases List.mem_cons.1 hj with rfl | hj
  · exact Or.inl rfl
  · rw [List.mem_singleton.1 hj]; exact Or.inr rfl

theorem or_l {x y i : ℕ} (h : x.testBit i = true) : (x ||| y).testBit i = true := by rw [Nat.testBit_or, h, Bool.true_or]
theorem or_r {x y i : ℕ} (h : y.testBit i = true) : (x ||| y).testBit i = true := by rw [Nat.testBit_or, h, Bool.or_true]

theorem notMem_image {n m : ℕ} {f : ℕ → V} (hf : Emb G n m f) {l : List ℕ} (hl : ∀ x ∈ l, x < n) {o : ℕ} (ho : o < n)
    (h : l.contains o = false) : f o ∉ l.map f := by
  intro hm
  obtain ⟨x, hx, hx'⟩ := List.mem_map.1 hm
  have := hf.inj x (hl x hx) o ho hx'
  subst this
  rw [List.contains_iff_mem.2 hx] at h; exact Bool.noConfusion h

theorem leg_sound (hl : ∀ x z w, ¬ LegEnd G x z w) {base : List (ℕ × ℕ)} {n m : ℕ} {f : ℕ → V} (hf : Emb G n m f) {x z w : ℕ}
    (h : (Why.leg x z w).ok base n m = true) :
    ∃ v, (∀ i < n, f i ≠ v) ∧ ∃ i < n, ((Why.leg x z w).set n).testBit i = true ∧ G.Adj v (f i) := by
  simp only [Why.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h1 := all_lt h1
  have hx := h1 x (by simp); have hz := h1 z (by simp); have hw := h1 w (by simp)
  by_contra hc
  have hc : ∀ v, (∀ i < n, f i ≠ v) → ∀ i < n, ((Why.leg x z w).set n).testBit i = true → ¬ G.Adj v (f i) :=
    fun v hv i hi hb e => hc ⟨v, hv, i, hi, hb, e⟩
  refine hl (f x) (f z) (f w) ⟨(hf.adj x hx z hz).2 h2, (hf.adj z hz w hw).2 h3, fun e => ?_, fun y hy => ?_,
    inside_two hf hz h6 fun v hv => hc v hv z hz (or_r (Nat.testBit_two_pow_self))⟩
  · rw [hf.inj x hx w hw e, Nat.beq_refl] at h4; exact Bool.noConfusion h4
  · obtain ⟨j, hj, rfl⟩ := inside_nbrs hf hx h5 (fun v hv => hc v hv x hx (or_l (Nat.testBit_two_pow_self))) hy
    rw [List.mem_singleton.1 hj]

theorem run_sound (hr : ∀ a b c d e o, ¬ Run G a b c d e o) {base : List (ℕ × ℕ)} {n m : ℕ} {f : ℕ → V} (hf : Emb G n m f)
    {o a b c d e : ℕ} (h : (Why.run o a b c d e).ok base n m = true) :
    ∃ v, (∀ i < n, f i ≠ v) ∧ ∃ i < n, ((Why.run o a b c d e).set n).testBit i = true ∧ G.Adj v (f i) := by
  simp only [Why.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, a0⟩, a1⟩, a2⟩, a3⟩, a4⟩, o1⟩, o2⟩, o3⟩, o4⟩, nd⟩, n0⟩, n5⟩ := h
  have h0 := all_lt h0
  have ho := h0 o (by simp); have ha := h0 a (by simp); have hb' := h0 b (by simp); have hc' := h0 c (by simp)
  have hd := h0 d (by simp); have he := h0 e (by simp)
  have hl : ∀ x ∈ [a, b, c, d], x < n := fun x hx => h0 x (by simp at hx ⊢; tauto)
  by_contra hc
  have hc : ∀ v, (∀ i < n, f i ≠ v) → ∀ i < n, ((Why.run o a b c d e).set n).testBit i = true → ¬ G.Adj v (f i) :=
    fun v hv i hi hb e => hc ⟨v, hv, i, hi, hb, e⟩
  have t : ∀ x : ℕ, (2 ^ x).testBit x = true := fun x => Nat.testBit_two_pow_self
  refine hr (f o) (f a) (f b) (f c) (f d) (f e) ⟨(hf.adj _ ho _ ha).2 a0, (hf.adj _ ha _ hb').2 a1,
    (hf.adj _ hb' _ hc').2 a2, (hf.adj _ hc' _ hd).2 a3, (hf.adj _ hd _ he).2 a4,
    inside_two hf ha o1 fun v hv => hc v hv a ha (or_l (or_l (or_l (t a)))),
    inside_two hf hb' o2 fun v hv => hc v hv b hb' (or_l (or_l (or_r (t b)))),
    inside_two hf hc' o3 fun v hv => hc v hv c hc' (or_l (or_r (t c))),
    inside_two hf hd o4 fun v hv => hc v hv d hd (or_r (t d)), ?_, notMem_image hf hl ho n0, notMem_image hf hl he n5⟩
  exact List.Nodup.map_on (fun x hx y hy => hf.inj x (hl x hx) y (hl y hy)) nd

theorem free_sound (hG : G.Preconnected) {base : List (ℕ × ℕ)} {n m : ℕ}
    (hb : (n, m) ∈ base → sym n m = true → ¬ Nonempty (gph n m ≃g G)) (hs : sym n m = true) {f : ℕ → V} (hf : Emb G n m f)
    (h : Why.free.ok base n m = true) :
    ∃ v, (∀ i < n, f i ≠ v) ∧ ∃ i < n, (Why.free.set n).testBit i = true ∧ G.Adj v (f i) := by
  simp only [Why.ok, Bool.and_eq_true] at h
  have hn : 0 < n := by simpa [Nat.blt_eq] using h.1
  have hm : (n, m) ∈ base := by simpa using h.2
  by_cases hv : ∃ v, ∀ i < n, f i ≠ v
  · obtain ⟨v, hv, i, hi, e⟩ := outside hG hn hf hv
    exact ⟨v, hv, i, hi, by simp [Why.set, hi], e⟩
  · push Not at hv
    refine (hb hm hs ?_).elim
    have hinj : Function.Injective fun i : Fin n => f i := fun i j e => Fin.ext (hf.inj i i.isLt j j.isLt e)
    have hsur : Function.Surjective fun i : Fin n => f i := fun v => by
      obtain ⟨i, hi, e⟩ := hv v; exact ⟨⟨i, hi⟩, e⟩
    exact ⟨⟨Equiv.ofBijective _ ⟨hinj, hsur⟩, fun {i j} => by
      rw [gph_adj hs]; exact hf.adj i i.isLt j j.isLt⟩⟩

/-- In a graph `G` without long legs and long runs, a vertex of the set `Why.set` has a neighbour outside. -/
theorem why_sound (hG : G.Preconnected) (hl : ∀ x z w, ¬ LegEnd G x z w) (hr : ∀ a b c d e o, ¬ Run G a b c d e o)
    {base : List (ℕ × ℕ)} {n m : ℕ} (hb : (n, m) ∈ base → sym n m = true → ¬ Nonempty (gph n m ≃g G)) (hs : sym n m = true)
    {f : ℕ → V} (hf : Emb G n m f) : ∀ {w : Why}, w.ok base n m = true →
    ∃ v, (∀ i < n, f i ≠ v) ∧ ∃ i < n, (w.set n).testBit i = true ∧ G.Adj v (f i)
  | .leg _ _ _, h => leg_sound hl hf h
  | .run _ _ _ _ _ _, h => run_sound hr hf h
  | .free, h => free_sound hG hb hs hf h

/-- **The search.** None of the graphs in a correct table is an induced subgraph of `G`. -/
theorem table_sound (hG : G.Preconnected) (hl : ∀ x z w, ¬ LegEnd G x z w) (hr : ∀ a b c d e o, ¬ Run G a b c d e o)
    {base : List (ℕ × ℕ)} (hb : ∀ q ∈ base, sym q.1 q.2 = true → ¬ Nonempty (gph q.1 q.2 ≃g G)) :
    ∀ (Es : List Entry) (known : List (ℕ × ℕ)), table base Es known = true →
      (∀ q ∈ known, sym q.1 q.2 = true ∧ ¬ Has G q.1 q.2) → ∀ E ∈ Es, sym E.n E.m = true ∧ ¬ Has G E.n E.m
  | [], _, _, _ => by simp
  | E :: Es, known, h, hk => by
    simp only [table, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hE : sym E.n E.m = true ∧ ¬ Has G E.n E.m := by
      refine ⟨h1, fun ⟨f, hf⟩ => ?_⟩
      obtain ⟨v, hv, i, hi, hi', e⟩ := why_sound hG hl hr (hb (E.n, E.m)) h1 hf h2
      exact tr_sound hk hf hv _ 0 0 h3 (by simp) (by simp) i hi hi' e
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · exact hE
    · refine table_sound hG hl hr hb Es _ h4 (fun q hq => ?_) F hF
      rcases List.mem_append.1 hq with hq | hq
      · exact hk q hq
      · rw [List.mem_singleton.1 hq]; exact hE

end Granular
