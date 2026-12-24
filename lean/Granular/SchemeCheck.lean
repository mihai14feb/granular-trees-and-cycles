import Granular.SchemeGrow

/-!
# Isomorphisms between graphs of schemes and graphs that are given by a number

`isoCheck` checks a list with the names of the vertices.
-/

namespace Granular
universe u v
variable {V : Type v} {G : SimpleGraph V} {S : Sch}

instance (S : Sch) (l : ℕ → ℕ) (a : ℕ × ℕ) : Decidable (S.Val l a) := inferInstanceAs (Decidable (_ ∧ _))
instance (S : Sch) (l : ℕ → ℕ) (a b : ℕ × ℕ) : Decidable (S.Nadj l a b) := inferInstanceAs (Decidable (_ ∨ _))

/-- Only the lengths of the threads of the scheme matter. -/
theorem Is.congr {l l' : ℕ → ℕ} {g : ℕ × ℕ → V} (h : Is G S l g) (h0 : 0 < S.t.length) (hl : ∀ i < S.t.length, l i = l' i) :
    Is G S l' g := by
  have hv : ∀ a, S.Val l' a ↔ S.Val l a := fun a => by
    simp only [Sch.Val]; constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
    · rw [hl _ h1]; exact h2
    · rw [← hl _ h1]; exact h2
  refine ⟨(hl 0 h0).symm.trans h.l0, fun a b ha hb => h.inj a b ((hv a).1 ha) ((hv b).1 hb), fun v => ?_, fun a b ha hb => ?_⟩
  · obtain ⟨a, ha, e⟩ := h.surj v; exact ⟨a, (hv a).2 ha, e⟩
  · rw [h.adj a b ((hv a).1 ha) ((hv b).1 hb)]; simp only [Sch.Nadj, hl _ ha.1, hl _ hb.1]

/-! ### Isomorphisms -/

/-- The list `N` contains the names of the vertices of the graph `gph q.1 q.2`. -/
def isoCheck (S : Sch) (L : List ℕ) (q : ℕ × ℕ) (N : List (ℕ × ℕ)) : Bool :=
  N.length == q.1 && (sym q.1 q.2 && (len L 0 == S.w && ((N.all fun a => decide (S.Val (len L) a)) &&
  (((List.range S.t.length).all fun i => (List.range (len L i)).all fun j => N.contains (i, j)) &&
  (List.range q.1).all fun a => (List.range q.1).all fun b => (a == b || N.getD a (0, 0) != N.getD b (0, 0)) &&
    decide (S.Nadj (len L) (N.getD a (0, 0)) (N.getD b (0, 0))) == adj q.2 a b))))

structure IsoSpec (S : Sch) (L : List ℕ) (q : ℕ × ℕ) (N : List (ℕ × ℕ)) : Prop where
  ln : N.length = q.1
  sy : sym q.1 q.2 = true
  l0 : len L 0 = S.w
  val : ∀ a < q.1, S.Val (len L) (N.getD a (0, 0))
  cover : ∀ a, S.Val (len L) a → a ∈ N
  inj : ∀ a < q.1, ∀ b < q.1, N.getD a (0, 0) = N.getD b (0, 0) → a = b
  ad : ∀ a < q.1, ∀ b < q.1, (S.Nadj (len L) (N.getD a (0, 0)) (N.getD b (0, 0)) ↔ adj q.2 a b = true)

theorem isoCheck_spec {L : List ℕ} {q : ℕ × ℕ} {N : List (ℕ × ℕ)} (h : isoCheck S L q N = true) : IsoSpec S L q N := by
  simp only [isoCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq, List.contains_iff_mem] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, fun a ha => ?_, fun a ha => h5 _ ha.1 _ ha.2, fun a ha b hb e => ?_, fun a ha b hb => ?_⟩
  · rw [List.getD_eq_getElem _ _ (h1 ▸ ha)]; exact h4 _ (List.getElem_mem _)
  · exact (h6 a ha b hb).1.resolve_right fun h => h e
  · rw [← (h6 a ha b hb).2, decide_eq_true_iff]

theorem IsoSpec.iso {L : List ℕ} {q : ℕ × ℕ} {N : List (ℕ × ℕ)} (h : IsoSpec S L q N) {g : ℕ × ℕ → V} (H : Is G S (len L) g) :
    Nonempty (gph q.1 q.2 ≃g G) := by
  have hb : Function.Bijective fun a : Fin q.1 => g (N.getD a (0, 0)) := by
    constructor
    · intro a b e
      exact Fin.ext (h.inj a a.2 b b.2 (H.inj _ _ (h.val a a.2) (h.val b b.2) e))
    · intro v
      obtain ⟨a, ha, rfl⟩ := H.surj v
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem (h.cover a ha)
      exact ⟨⟨i, h.ln ▸ hi⟩, by simp only [List.getD_eq_getElem _ _ hi, e]⟩
  refine ⟨⟨Equiv.ofBijective _ hb, fun {a b} => ?_⟩⟩
  rw [gph_adj h.sy, ← h.ad a a.2 b b.2]
  exact H.adj _ _ (h.val a a.2) (h.val b b.2)

theorem IsoSpec.is {L : List ℕ} {q : ℕ × ℕ} {N : List (ℕ × ℕ)} (h : IsoSpec S L q N) (h0 : 0 < q.1) (f : gph q.1 q.2 ≃g G) :
    ∃ g, Is G S (len L) g := by
  have key : ∀ a, S.Val (len L) a → ∃ h' : N.idxOf a < q.1, N.getD (N.idxOf a) (0, 0) = a := fun a ha => by
    have h1 := List.idxOf_lt_length_iff.2 (h.cover a ha)
    exact ⟨h.ln ▸ h1, by rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_idxOf h1⟩
  have : Is (gph q.1 q.2) S (len L) fun a => if h' : N.idxOf a < q.1 then ⟨N.idxOf a, h'⟩ else ⟨0, h0⟩ := by
    refine ⟨h.l0, fun a b ha hb e => ?_, fun v => ?_, fun a b ha hb => ?_⟩
    · obtain ⟨a1, a2⟩ := key a ha
      obtain ⟨b1, b2⟩ := key b hb
      simp only [a1, b1, dite_true, Fin.mk.injEq] at e
      rw [← a2, e, b2]
    · refine ⟨_, h.val v v.2, ?_⟩
      obtain ⟨a1, a2⟩ := key _ (h.val v v.2)
      simp only [a1, dite_true]
      exact Fin.ext (h.inj _ a1 _ v.2 a2)
    · obtain ⟨a1, a2⟩ := key a ha
      obtain ⟨b1, b2⟩ := key b hb
      simp only [a1, b1, dite_true]
      rw [gph_adj h.sy, ← h.ad _ a1 _ b1, a2, b2]
  exact ⟨_, this.map f⟩

end Granular
