import Granular.Classify

/-!
# Graphs with legs and arcs of any length

A scheme consists of a small graph, the core, and of threads. A thread starts at a vertex of the core; it is an arc if it also ends
at a vertex of the core, and a leg otherwise. `Is G S l g` says that `G` is the graph of the scheme `S` in which the thread `i` has
`l i` vertices outside of the core. The vertices have names: `(0, u)` is the vertex `u` of the core, and `(i, j)` with `i ≥ 1` is the
vertex number `j` of the thread `i`. The map `g` sends the names to the vertices of `G`.
-/

namespace Granular
universe u v

/-- The core has the vertices `0, …, w - 1` and the adjacency bits `m`. The entry `i ≥ 1` of `t` consists of the start and the end
of the thread `i`. The end is at least `w` if the thread is a leg. The entry `0` of `t` is not used. -/
structure Sch where
  w : ℕ
  m : ℕ
  t : List (ℕ × ℕ)

namespace Sch
variable (S : Sch) (l : ℕ → ℕ)

/-- The start of the thread `i`. -/
def st (i : ℕ) : ℕ := (S.t.getD i (0, 0)).1
/-- The end of the thread `i`. -/
def en (i : ℕ) : ℕ := (S.t.getD i (0, 0)).2

/-- The names of the vertices. Here `l 0` is the number of vertices of the core. -/
def Val (a : ℕ × ℕ) : Prop := a.1 < S.t.length ∧ a.2 < l a.1

/-- Adjacent names. -/
def Nadj (a b : ℕ × ℕ) : Prop :=
  (a.1 = 0 ∧ b.1 = 0 ∧ adj S.m a.2 b.2 = true) ∨
  (a.1 = 0 ∧ b.1 ≠ 0 ∧ ((b.2 = 0 ∧ a.2 = S.st b.1) ∨ (b.2 + 1 = l b.1 ∧ a.2 = S.en b.1))) ∨
  (a.1 ≠ 0 ∧ b.1 = 0 ∧ ((a.2 = 0 ∧ b.2 = S.st a.1) ∨ (a.2 + 1 = l a.1 ∧ b.2 = S.en a.1))) ∨
  (a.1 ≠ 0 ∧ a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2))

/-- The vertices on the thread `i` in their order: number `0` is the start, number `l i + 1` is the end. -/
def pos (i k : ℕ) : ℕ × ℕ := if k = 0 then (0, S.st i) else if k ≤ l i then (i, k - 1) else (0, S.en i)

end Sch

/-- `G` is the graph of the scheme `S` with threads of the lengths `l`. -/
structure Is {V : Type v} (G : SimpleGraph V) (S : Sch) (l : ℕ → ℕ) (g : ℕ × ℕ → V) : Prop where
  l0 : l 0 = S.w
  inj : ∀ a b, S.Val l a → S.Val l b → g a = g b → a = b
  surj : ∀ v, ∃ a, S.Val l a ∧ g a = v
  adj : ∀ a b, S.Val l a → S.Val l b → (G.Adj (g a) (g b) ↔ S.Nadj l a b)

/-! ### One more vertex on a thread -/

/-- The thread `i` with one more vertex. -/
def inc (l : ℕ → ℕ) (i : ℕ) : ℕ → ℕ := fun j => if j = i then l j + 1 else l j

/-- The new names of the old vertices if there is a new vertex number `k` on the thread `i`. -/
def skip (i k : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := if a.1 = i ∧ k ≤ a.2 then (a.1, a.2 + 1) else a

/-- The old names of the vertices other than `(i, k)`. -/
def unskip (i k : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := if a.1 = i ∧ k < a.2 then (a.1, a.2 - 1) else a

section arith
variable {S : Sch} {l : ℕ → ℕ} {i k : ℕ}

theorem unskip_skip (a : ℕ × ℕ) : unskip i k (skip i k a) = a := by
  obtain ⟨p, q⟩ := a; simp only [skip, unskip]; grind

theorem skip_unskip {a : ℕ × ℕ} (h : a ≠ (i, k)) : skip i k (unskip i k a) = a := by
  obtain ⟨p, q⟩ := a; simp only [ne_eq, Prod.mk.injEq, skip, unskip] at *; grind

theorem skip_ne (a : ℕ × ℕ) : skip i k a ≠ (i, k) := by
  obtain ⟨p, q⟩ := a; simp only [skip]; grind

theorem val_skip (a : ℕ × ℕ) (hk : k ≤ l i) : S.Val (inc l i) (skip i k a) ↔ S.Val l a := by
  obtain ⟨p, q⟩ := a
  simp only [Sch.Val, skip, inc]
  by_cases hp : p = i
  · subst hp; by_cases hq : k ≤ q <;> simp [hq]; omega
  · simp [hp]

theorem val_new (hi : i < S.t.length) (hk : k ≤ l i) : S.Val (inc l i) (i, k) := by
  simp only [Sch.Val, inc, ite_true]; omega

theorem val_unskip {a : ℕ × ℕ} (hk : k ≤ l i) (h : a ≠ (i, k)) (ha : S.Val (inc l i) a) : S.Val l (unskip i k a) := by
  rw [← val_skip _ hk, skip_unskip h]; exact ha

/-- The pair `a`, `b` consists of the neighbours of the new vertex. -/
def Pair (S : Sch) (l : ℕ → ℕ) (i k : ℕ) (a b : ℕ × ℕ) : Prop :=
  (a = S.pos l i k ∧ b = S.pos l i (k + 1)) ∨ (b = S.pos l i k ∧ a = S.pos l i (k + 1))

theorem nadj_skip (hi : i ≠ 0) (hl : 1 ≤ l i) (hk : k ≤ l i) (hloop : S.st i = S.en i → 2 ≤ l i)
    {a b : ℕ × ℕ} (ha : S.Val l a) (hb : S.Val l b) :
    S.Nadj (inc l i) (skip i k a) (skip i k b) ↔ S.Nadj l a b ∧ ¬ Pair S l i k a b := by
  obtain ⟨p, q⟩ := a
  obtain ⟨p', q'⟩ := b
  simp only [Sch.Val] at ha hb
  by_cases h1 : p = i <;> by_cases h2 : p' = i
  · subst h1; subst h2
    simp only [Sch.Nadj, Pair, Sch.pos, skip, inc]
    split_ifs <;> simp_all <;> omega
  · subst h1
    by_cases h0 : p' = 0
    · subst h0
      simp only [Sch.Nadj, Pair, Sch.pos, skip, inc]
      split_ifs <;> simp_all <;> omega
    · simp only [Sch.Nadj, Pair, Sch.pos, skip, inc]
      split_ifs <;> simp_all <;> omega
  · subst h2
    by_cases h0 : p = 0
    · subst h0
      simp only [Sch.Nadj, Pair, Sch.pos, skip, inc]
      split_ifs <;> simp_all <;> omega
    · simp only [Sch.Nadj, Pair, Sch.pos, skip, inc]
      split_ifs <;> simp_all <;> omega
  · simp only [Sch.Nadj, Pair, Sch.pos, skip, inc]
    split_ifs <;> simp_all <;> omega

theorem nadj_new (hi : i ≠ 0) (hk : k ≤ l i) {b : ℕ × ℕ} (hb : S.Val l b) :
    S.Nadj (inc l i) (i, k) (skip i k b) ↔ b = S.pos l i k ∨ b = S.pos l i (k + 1) := by
  obtain ⟨p', q'⟩ := b
  simp only [Sch.Val] at hb
  by_cases h2 : p' = i
  · subst h2
    simp only [Sch.Nadj, Sch.pos, skip, inc]
    split_ifs <;> simp_all <;> omega
  · simp only [Sch.Nadj, Sch.pos, skip, inc]
    by_cases h0 : p' = 0 <;> split_ifs <;> simp_all <;> omega

theorem Sch.Nadj.symm (hs : ∀ a b, adj S.m a b = true → a < S.w → b < S.w → adj S.m b a = true) (h0 : l 0 = S.w) {a b : ℕ × ℕ}
    (ha : S.Val l a) (hb : S.Val l b) (h : S.Nadj l a b) : S.Nadj l b a := by
  obtain ⟨p, q⟩ := a
  obtain ⟨p', q'⟩ := b
  simp only [Sch.Val, Sch.Nadj] at *
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, h, h'⟩ | ⟨h, rfl, h'⟩ | ⟨h, rfl, h'⟩
  · exact Or.inl ⟨rfl, rfl, hs _ _ h (h0 ▸ ha.2) (h0 ▸ hb.2)⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h, rfl, h'⟩))
  · exact Or.inr (Or.inl ⟨rfl, h, h'⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h, rfl, h'.symm⟩))

end arith
end Granular
