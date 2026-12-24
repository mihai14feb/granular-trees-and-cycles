import Granular.Transport

/-!
# Graphs given by a number

The graph `gph n m` has the vertices `0, …, n - 1`, and `i`, `j` are adjacent if the bit `16 i + j` of `m` is set.
`Has G n m` says that `gph n m` is an induced subgraph of `G`.
-/

namespace Granular
universe u v

/-- Bit `16 i + j` of `m`. -/
def adj (m i j : ℕ) : Bool := m.testBit (16 * i + j)

/-- The bits of `m` are symmetric and vanish on the diagonal, for `n` vertices. -/
def sym (n m : ℕ) : Bool := (List.range n).all fun i => !adj m i i && (List.range i).all fun j => adj m i j == adj m j i

theorem sym_spec {n m : ℕ} (h : sym n m = true) {i j : ℕ} (hi : i < n) (hj : j < n) :
    adj m i i = false ∧ adj m i j = adj m j i := by
  simp only [sym, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  refine ⟨(h i hi).1, ?_⟩
  rcases lt_trichotomy i j with h' | rfl | h'
  · exact ((h j hj).2 i h').symm
  · rfl
  · exact (h i hi).2 j h'

/-- The graph on `0, …, n - 1` with the adjacency bits `m`. -/
def gph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (adj m i j = true ∨ adj m j i = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n m : ℕ) : DecidableRel (gph n m).Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ _))

theorem gph_adj {n m : ℕ} (h : sym n m = true) (i j : Fin n) : (gph n m).Adj i j ↔ adj m i j = true := by
  have h1 := sym_spec h i.isLt j.isLt
  constructor
  · rintro ⟨-, h2 | h2⟩
    · exact h2
    · rw [h1.2]; exact h2
  · intro h2
    refine ⟨?_, Or.inl h2⟩
    rintro rfl; rw [h1.1] at h2; exact Bool.noConfusion h2

variable {V : Type v}

/-- The map `f` embeds the graph with the bits `m` as an induced subgraph. Only the values below `n` matter. -/
structure Emb (G : SimpleGraph V) (n m : ℕ) (f : ℕ → V) : Prop where
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  adj : ∀ i < n, ∀ j < n, G.Adj (f i) (f j) ↔ adj m i j = true

/-- The graph with the bits `m` is an induced subgraph of `G`. -/
def Has (G : SimpleGraph V) (n m : ℕ) : Prop := ∃ f, Emb G n m f

/-- A check of `n` values, for pairs `i < j`. -/
def pairs (n : ℕ) (p : ℕ → ℕ → Bool) : Bool := (List.range n).all fun j => (List.range j).all fun i => p i j

theorem pairs_spec {n : ℕ} {p : ℕ → ℕ → Bool} (h : pairs n p = true) {i j : ℕ} (hij : i < j) (hj : j < n) : p i j = true := by
  simp only [pairs, List.all_eq_true, List.mem_range] at h; exact h j hj i hij

theorem Emb.mk' {G : SimpleGraph V} {n m : ℕ} {f : ℕ → V} (hs : sym n m = true)
    (h : ∀ i j, i < j → j < n → f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ Granular.adj m i j = true)) : Emb G n m f where
  inj i hi j hj e := by
    rcases lt_trichotomy i j with h' | h' | h'
    · exact ((h i j h' hj).1 e).elim
    · exact h'
    · exact ((h j i h' hi).1 e.symm).elim
  adj i hi j hj := by
    rcases lt_trichotomy i j with h' | rfl | h'
    · exact (h i j h' hj).2
    · simp [(sym_spec hs hi hi).1]
    · rw [G.adj_comm, (h j i h' hi).2, (sym_spec hs hi hj).2]

theorem Emb.embedding {G : SimpleGraph V} {n m : ℕ} {f : ℕ → V} (hs : sym n m = true) (h : Emb G n m f) :
    Nonempty (gph n m ↪g G) :=
  ⟨⟨⟨fun i => f i, fun i j e => Fin.ext (h.inj i i.isLt j j.isLt e)⟩, fun {i j} => by
    rw [gph_adj hs]; exact h.adj i i.isLt j j.isLt⟩⟩

theorem emb_of_embedding {G : SimpleGraph V} {n m : ℕ} (hs : sym n m = true) (hn : 0 < n) (g : gph n m ↪g G) :
    Emb G n m fun i => if h : i < n then g ⟨i, h⟩ else g ⟨0, hn⟩ where
  inj i hi j hj e := by
    simp only [hi, hj, dite_true] at e; simpa using g.injective e
  adj i hi j hj := by
    simp only [hi, hj, dite_true]; rw [g.map_adj_iff, gph_adj hs]

/-- The digit number `i` of `e` in base 16. Such a number codes the list of its digits. -/
def dig (e i : ℕ) : ℕ := (e >>> (4 * i)) % 16

/-- The digits of `e` embed the graph with the bits `m` into the graph with the bits `m'`. -/
def sub (n m n' m' : ℕ) (e : ℕ) : Bool :=
  (List.range n).all (fun i => Nat.blt (dig e i) n') &&
  pairs n fun i j => !Nat.beq (dig e i) (dig e j) && (adj m i j == adj m' (dig e i) (dig e j))

theorem Emb.sub {G : SimpleGraph V} {n m n' m' : ℕ} {f : ℕ → V} {e : ℕ} (h : Emb G n' m' f) (hs : sym n m = true)
    (he : sub n m n' m' e = true) : Emb G n m fun i => f (dig e i) := by
  simp only [Granular.sub, Bool.and_eq_true, List.all_eq_true, List.mem_range] at he
  refine Emb.mk' hs fun i j hij hj => ?_
  have h1 := pairs_spec he.2 hij hj
  have li : dig e i < n' := by simpa [Nat.blt_eq] using he.1 i (hij.trans hj)
  have lj : dig e j < n' := by simpa [Nat.blt_eq] using he.1 j hj
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
  refine ⟨fun e' => ?_, ?_⟩
  · have := h.inj _ li _ lj e'
    rw [this, Nat.beq_refl] at h1; exact Bool.noConfusion h1.1
  · rw [h.adj _ li _ lj, h1.2]

/-- Induced subgraphs of granular graphs are granular. -/
theorem Gr.sub {K : Type u} [Field K] {n m n' m' : ℕ} {e : ℕ} (h : Gr K (gph n' m')) (hs' : sym n' m' = true)
    (hn : 0 < n') (hs : sym n m = true) (he : Granular.sub n m n' m' e = true) : Gr K (gph n m) := by
  obtain ⟨g⟩ := ((emb_of_embedding hs' hn SimpleGraph.Embedding.refl).sub hs he).embedding hs
  exact h.of_embedding g

end Granular
