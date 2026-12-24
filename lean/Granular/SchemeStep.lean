import Granular.Scheme

/-!
# Reductions of graphs that are given by a scheme

The two reductions shorten one thread by one vertex (`Is.good_leg`, `Is.good_arc`). Conversely, if a reduction of `G` is given by a
scheme and the scheme satisfies the condition `Fine`, then `G` is given by the same scheme with one more vertex on one thread
(`Is.of_leg`, `Is.of_arc`).
-/

namespace Granular
universe u v
variable {V : Type v} {G : SimpleGraph V} {S : Sch} {l : ℕ → ℕ} {i k : ℕ}

theorem Is.map {V' : Type*} {G' : SimpleGraph V'} {g : ℕ × ℕ → V} (h : Is G S l g) (e : G ≃g G') : Is G' S l (e ∘ g) where
  l0 := h.l0
  inj a b ha hb hab := h.inj a b ha hb (e.injective hab)
  surj v := by obtain ⟨a, ha, hv⟩ := h.surj (e.symm v); exact ⟨a, ha, by simp [hv]⟩
  adj a b ha hb := by rw [← h.adj a b ha hb]; exact e.map_adj_iff

/-- The thread `i` exists, and its length is not too small. -/
structure Thr (S : Sch) (l : ℕ → ℕ) (i : ℕ) : Prop where
  ne : i ≠ 0
  lt : i < S.t.length
  one : 1 ≤ l i
  st : S.st i < S.w
  loop : S.st i = S.en i → 2 ≤ l i

theorem nadj_comm (hs : sym S.w S.m = true) (h0 : l 0 = S.w) {a b : ℕ × ℕ} (ha : S.Val l a) (hb : S.Val l b) :
    S.Nadj l a b ↔ S.Nadj l b a := by
  have hs' : ∀ a b, adj S.m a b = true → a < S.w → b < S.w → adj S.m b a = true := fun a b h ha hb => by
    rw [← (sym_spec hs ha hb).2]; exact h
  exact ⟨Sch.Nadj.symm hs' h0 ha hb, Sch.Nadj.symm hs' h0 hb ha⟩

theorem pair_nadj (t : Thr S l i) (hk : k ≤ l i) {a b : ℕ × ℕ} (h0 : l 0 = S.w) (ha : S.Val l a) (hb : S.Val l b)
    (h : Pair S l i k a b) : S.Nadj l a b := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := t
  obtain ⟨p, q⟩ := a
  obtain ⟨p', q'⟩ := b
  simp only [Sch.Val, Pair, Sch.pos, Sch.Nadj] at *
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> split_ifs at h h' <;> simp_all <;> omega

theorem val_new_cases (hk : k ≤ l i) {b : ℕ × ℕ} (hb : S.Val (inc l i) b) :
    b = (i, k) ∨ ∃ a, S.Val l a ∧ b = skip i k a := by
  by_cases h : b = (i, k)
  · exact Or.inl h
  · exact Or.inr ⟨_, val_unskip hk h hb, (skip_unskip h).symm⟩

theorem inc_zero (hi : i ≠ 0) : inc l i 0 = l 0 := by simp [inc, hi.symm]

/-- **One more vertex.** -/
theorem Is.insert (hs : sym S.w S.m = true) {x : V} {H : SimpleGraph {v // v ≠ x}} {g : ℕ × ℕ → {v // v ≠ x}} (h : Is H S l g)
    (t : Thr S l i) (hk : k ≤ l i)
    (h1 : ∀ a b, S.Val l a → S.Val l b → (G.Adj (g a) (g b) ↔ H.Adj (g a) (g b) ∧ ¬ Pair S l i k a b))
    (h2 : ∀ b, S.Val l b → (G.Adj x (g b) ↔ b = S.pos l i k ∨ b = S.pos l i (k + 1))) :
    Is G S (inc l i) (fun a => if a = (i, k) then x else g (unskip i k a)) where
  l0 := (inc_zero t.ne).trans h.l0
  surj v := by
    by_cases hv : v = x
    · exact ⟨(i, k), val_new t.lt hk, by simp [hv]⟩
    · obtain ⟨a, ha, e⟩ := h.surj ⟨v, hv⟩
      exact ⟨skip i k a, (val_skip a hk).2 ha, by simp [skip_ne, unskip_skip, e]⟩
  inj a b ha hb hab := by
    rcases val_new_cases hk ha with rfl | ⟨a, ha', rfl⟩ <;> rcases val_new_cases hk hb with rfl | ⟨b, hb', rfl⟩
    · rfl
    · simp only [skip_ne, unskip_skip, ite_true, ite_false] at hab; exact ((g b).2 hab.symm).elim
    · simp only [skip_ne, unskip_skip, ite_true, ite_false] at hab; exact ((g a).2 hab).elim
    · simp only [skip_ne, unskip_skip, ite_false] at hab
      rw [h.inj a b ha' hb' (Subtype.ext hab)]
  adj a b ha hb := by
    rcases val_new_cases hk ha with rfl | ⟨a, ha', rfl⟩ <;> rcases val_new_cases hk hb with rfl | ⟨b, hb', rfl⟩
    · simp only [ite_true, G.irrefl, false_iff, Sch.Nadj]
      have := t.ne; omega
    · simp only [skip_ne, unskip_skip, ite_true, ite_false]
      rw [h2 b hb', nadj_new t.ne hk hb']
    · simp only [skip_ne, unskip_skip, ite_true, ite_false]
      rw [G.adj_comm, h2 a ha', nadj_comm hs ((inc_zero t.ne).trans h.l0) ha hb, nadj_new t.ne hk ha']
    · simp only [skip_ne, unskip_skip, ite_false]
      rw [h1 a b ha' hb', h.adj a b ha' hb', nadj_skip t.ne t.one hk t.loop ha' hb']

/-- **One vertex less.** -/
theorem Is.remove {g : ℕ × ℕ → V} (h : Is G S (inc l i) g) (t : Thr S l i) (hk : k ≤ l i) {x : V} (hx : g (i, k) = x)
    {H : SimpleGraph {v // v ≠ x}} (y : {v // v ≠ x})
    (h1 : ∀ a b, S.Val l a → S.Val l b → ∀ ha hb, (H.Adj ⟨g (skip i k a), ha⟩ ⟨g (skip i k b), hb⟩ ↔
      G.Adj (g (skip i k a)) (g (skip i k b)) ∨ Pair S l i k a b)) :
    ∃ g', Is H S l g' := by
  classical
  have h0 : l 0 = S.w := (inc_zero t.ne).symm.trans h.l0
  have key : ∀ a, S.Val l a → g (skip i k a) ≠ x := fun a ha e =>
    skip_ne a (h.inj _ _ ((val_skip a hk).2 ha) (val_new t.lt hk) (e.trans hx.symm))
  refine ⟨fun a => if ha : g (skip i k a) = x then y else ⟨_, ha⟩, h0, fun a b ha hb hab => ?_, fun v => ?_, fun a b ha hb => ?_⟩
  · simp only [key a ha, key b hb, dite_false, Subtype.mk.injEq] at hab
    have := h.inj _ _ ((val_skip a hk).2 ha) ((val_skip b hk).2 hb) hab
    rw [← unskip_skip (i := i) (k := k) a, this, unskip_skip]
  · obtain ⟨b, hb, e⟩ := h.surj v.1
    rcases val_new_cases hk hb with rfl | ⟨a, ha, rfl⟩
    · exact (v.2 (e.symm.trans hx)).elim
    · exact ⟨a, ha, by simp only [key a ha, dite_false]; exact Subtype.ext e⟩
  · simp only [key a ha, key b hb, dite_false]
    rw [h1 a b ha hb (key a ha) (key b hb), h.adj _ _ ((val_skip a hk).2 ha) ((val_skip b hk).2 hb), nadj_skip t.ne t.one hk t.loop ha hb]
    have := pair_nadj (a := a) (b := b) t hk h0 ha hb
    by_cases hp : Pair S l i k a b
    · exact iff_of_true (Or.inr hp) (this hp)
    · exact ⟨fun h => h.elim (fun h => h.1) fun h => (hp h).elim, fun h => Or.inl ⟨h, hp⟩⟩

/-! ### Shorter threads -/

/-- **Shorter legs.** -/
theorem Is.good_leg {g : ℕ × ℕ → V} (h : Is G S (inc l i) g) (t : Thr S l i) (he : S.w ≤ S.en i)
    (ih : ∀ (V' : Type v) (H : SimpleGraph V') g', Is H S l g' → Good H) : Good G := by
  have h0 : l 0 = S.w := (inc_zero t.ne).symm.trans h.l0
  obtain ⟨t1, t2, t3, t4, -⟩ := id t
  have li : inc l i i = l i + 1 := by simp [inc]
  have vx : S.Val (inc l i) (i, l i) := ⟨t2, by simp only [li]; omega⟩
  have vz : S.Val (inc l i) (i, l i - 1) := ⟨t2, by simp only [li]; omega⟩
  obtain ⟨w, vw, hw⟩ : ∃ w, S.Val (inc l i) w ∧ ((l i = 1 ∧ w = (0, S.st i)) ∨ (2 ≤ l i ∧ w = (i, l i - 2))) := by
    by_cases h1 : l i = 1
    · exact ⟨_, ⟨by simp only; omega, by simp only [inc_zero t1, h0]; exact t4⟩, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨(i, l i - 2), ⟨t2, by simp only [li]; omega⟩, Or.inr ⟨by omega, rfl⟩⟩
  have hl : LegEnd G (g (i, l i)) (g (i, l i - 1)) (g w) := by
    refine ⟨?_, ?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
    · rw [h.adj _ _ vx vz]; simp only [Sch.Nadj, li]; grind
    · rw [h.adj _ _ vz vw]; rcases hw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp only [Sch.Nadj, li] <;> grind
    · intro e
      have := h.inj _ _ vx vw e
      rcases hw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp only [Prod.mk.injEq] at this <;> omega
    · obtain ⟨⟨p, q⟩, hb, rfl⟩ := h.surj y
      rw [h.adj _ _ vx hb] at hy
      congr 1
      simp only [Sch.Nadj, Sch.Val, Prod.mk.injEq] at hy hb ⊢
      by_cases hp : p = 0
      · subst hp; rw [inc_zero t1, h0] at hb; simp only [li] at hy; omega
      · have : p = i := by omega
        subst this; simp only [li] at hy hb; omega
    · obtain ⟨⟨p, q⟩, hb, rfl⟩ := h.surj y
      rw [h.adj _ _ vz hb] at hy
      have : (p, q) = (i, l i) ∨ (p, q) = w := by
        rcases hw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp only [Sch.Nadj, Sch.Val, Prod.mk.injEq] at hy hb ⊢ <;>
          by_cases hp : p = 0
        · subst hp; rw [inc_zero t1, h0] at hb; simp only [li] at hy; omega
        · have : p = i := by omega
          subst this; simp only [li] at hy hb; omega
        · subst hp; rw [inc_zero t1, h0] at hb; simp only [li] at hy; omega
        · have : p = i := by omega
          subst this; simp only [li] at hy hb; omega
      rcases this with e | e <;> simp [e]
  obtain ⟨g', hg'⟩ := h.remove t le_rfl rfl (H := del G (g (i, l i))) ⟨_, hl.xz.ne'⟩ fun a b ha hb ha' hb' => by
    have : ¬ Pair S l i (l i) a b := by
      obtain ⟨p, q⟩ := a
      obtain ⟨p', q'⟩ := b
      simp only [Sch.Val] at ha hb
      simp only [Pair, Sch.pos]
      rintro (⟨-, h1⟩ | ⟨-, h1⟩) <;> split_ifs at h1 <;> simp only [Prod.mk.injEq] at h1 <;> try omega
      · obtain ⟨rfl, rfl⟩ := h1; omega
      · obtain ⟨rfl, rfl⟩ := h1; omega
    simp only [this, or_false]
    exact Iff.rfl
  exact Good.leg hl (ih _ _ g' hg')

theorem skip3 (hl : 3 ≤ l i) (c : ℕ × ℕ) : skip i 3 c = (i, 2) ↔ c = S.pos l i 3 := by
  obtain ⟨p, q⟩ := c
  simp only [Sch.pos, skip]
  grind

theorem skip4 {c w : ℕ × ℕ} (hc : S.Val l c) (hw : (l i = 3 ∧ w = (0, S.en i)) ∨ (4 ≤ l i ∧ w = (i, 4))) :
    skip i 3 c = w ↔ c = S.pos l i (3 + 1) := by
  obtain ⟨p, q⟩ := c
  simp only [Sch.Val] at hc
  rcases hw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp only [Sch.pos, skip] <;> grind

/-- **Shorter arcs.** -/
theorem Is.good_arc {g : ℕ × ℕ → V} (h : Is G S (inc l i) g) (t : Thr S l i) (he : S.en i < S.w) (hl3 : 3 ≤ l i)
    (ih : ∀ (V' : Type v) (H : SimpleGraph V') g', Is H S l g' → Good H) : Good G := by
  have h0 : l 0 = S.w := (inc_zero t.ne).symm.trans h.l0
  obtain ⟨t1, t2, t3, t4, -⟩ := id t
  have li : inc l i i = l i + 1 := by simp [inc]
  have v0 : S.Val (inc l i) (0, S.st i) := ⟨by simp only; omega, by simp only [inc_zero t1, h0]; exact t4⟩
  have v1 : S.Val (inc l i) (i, 0) := ⟨t2, by simp only [li]; omega⟩
  have v2 : S.Val (inc l i) (i, 1) := ⟨t2, by simp only [li]; omega⟩
  have v3 : S.Val (inc l i) (i, 2) := ⟨t2, by simp only [li]; omega⟩
  have v4 : S.Val (inc l i) (i, 3) := ⟨t2, by simp only [li]; omega⟩
  obtain ⟨w, vw, hw⟩ : ∃ w, S.Val (inc l i) w ∧ ((l i = 3 ∧ w = (0, S.en i)) ∨ (4 ≤ l i ∧ w = (i, 4))) := by
    by_cases h1 : l i = 3
    · exact ⟨_, ⟨by simp only; omega, by simp only [inc_zero t1, h0]; exact he⟩, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨(i, 4), ⟨t2, by simp only [li]; omega⟩, Or.inr ⟨by omega, rfl⟩⟩
  have nb : ∀ a, S.Val (inc l i) a → ∀ p q, (∀ b, S.Val (inc l i) b → S.Nadj (inc l i) a b → b = p ∨ b = q) →
      ∀ y, G.Adj (g a) y → y = g p ∨ y = g q := by
    intro a ha p q H y hy
    obtain ⟨b, hb, rfl⟩ := h.surj y
    rw [h.adj _ _ ha hb] at hy
    exact (H b hb hy).imp (congrArg g) (congrArg g)
  have hr : Run G (g (0, S.st i)) (g (i, 0)) (g (i, 1)) (g (i, 2)) (g (i, 3)) (g w) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, nb _ v1 _ _ ?_, nb _ v2 _ _ ?_, nb _ v3 _ _ ?_, nb _ v4 _ _ ?_, ?_, ?_, ?_⟩
    · rw [h.adj _ _ v0 v1]; simp only [Sch.Nadj]; simp; omega
    · rw [h.adj _ _ v1 v2]; simp only [Sch.Nadj]; simp; omega
    · rw [h.adj _ _ v2 v3]; simp only [Sch.Nadj]; simp; omega
    · rw [h.adj _ _ v3 v4]; simp only [Sch.Nadj]; simp; omega
    · rw [h.adj _ _ v4 vw]; rcases hw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp only [Sch.Nadj, li] <;> simp <;> omega
    · rintro ⟨p, q⟩ hb hy
      simp only [Sch.Nadj, Sch.Val, Prod.mk.injEq, li] at *; omega
    · rintro ⟨p, q⟩ hb hy
      simp only [Sch.Nadj, Sch.Val, Prod.mk.injEq, li] at *; omega
    · rintro ⟨p, q⟩ hb hy
      simp only [Sch.Nadj, Sch.Val, Prod.mk.injEq, li] at *; omega
    · rintro ⟨p, q⟩ hb hy
      by_cases hp : p = i
      · subst hp; rcases hw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp only [Sch.Nadj, Sch.Val, li] at hb hy <;> grind
      · rcases hw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp only [Sch.Nadj, Sch.Val, li] at hb hy <;> grind
    · have := fun a b ha hb => mt (h.inj a b ha hb)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨this _ _ v1 v2 ?_, this _ _ v1 v3 ?_, this _ _ v1 v4 ?_⟩, ⟨this _ _ v2 v3 ?_, this _ _ v2 v4 ?_⟩, this _ _ v3 v4 ?_⟩ <;> simp
    · have := fun a b ha hb => mt (h.inj a b ha hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨this _ _ v0 v1 ?_, this _ _ v0 v2 ?_, this _ _ v0 v3 ?_, this _ _ v0 v4 ?_⟩ <;> simp <;> omega
    · have := fun a b ha hb => mt (h.inj a b ha hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨this _ _ vw v1 ?_, this _ _ vw v2 ?_, this _ _ vw v3 ?_, this _ _ vw v4 ?_⟩ <;>
        rcases hw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp <;> omega
  obtain ⟨g', hg'⟩ := h.remove t hl3 rfl (H := contract G (g (i, 3)) (g (i, 2)) (g w)) ⟨_, hr.a₃.ne⟩ fun a b ha hb ha' hb' => by
    have hp : Pair S l i 3 a b ↔ s(g (skip i 3 a), g (skip i 3 b)) = s(g (i, 2), g w) := by
      have hh : ∀ c d, S.Val l c → S.Val (inc l i) d → (g (skip i 3 c) = g d ↔ skip i 3 c = d) := fun c d hc hd =>
        ⟨h.inj _ _ ((val_skip c hl3).2 hc) hd, congrArg g⟩
      rw [Sym2.eq_iff, hh a _ ha v3, hh a _ ha vw, hh b _ hb v3, hh b _ hb vw, skip3 (S := S) hl3 a, skip3 (S := S) hl3 b,
        skip4 ha hw, skip4 hb hw]
      exact or_congr Iff.rfl and_comm
    rw [hp]
    refine ⟨fun h => h.2, fun h' => ⟨fun e => ?_, h'⟩⟩
    have e := congrArg Subtype.val e
    simp only at e
    rcases h' with h' | h'
    · rw [e] at h'; exact G.irrefl h'
    · rw [e] at h'
      rcases Sym2.eq_iff.1 h' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hr.ne₅₃ (e2.symm.trans e1)
      · exact hr.ne₅₃ (e1.symm.trans e2)
  exact Good.arc hr (ih _ _ g' hg')

end Granular
