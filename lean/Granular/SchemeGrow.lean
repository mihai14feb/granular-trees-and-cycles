import Granular.SchemeStep

/-!
# Longer threads

If a reduction of `G` is given by a scheme, then so is `G`, with one more vertex on one of the threads. This needs that the core
has no vertex that looks like the end of a leg or like a vertex in the middle of a long arc (`Fine`).
-/

namespace Granular
universe u v
variable {V : Type v} {G : SimpleGraph V} {S : Sch} {l : ℕ → ℕ} {i k : ℕ}

/-- The lengths in a list. -/
def len (L : List ℕ) (i : ℕ) : ℕ := L.getD i 0

/-- The vertex `u` of the core has at least three neighbours. -/
def Deg3 (S : Sch) (l : ℕ → ℕ) (u : ℕ) : Prop := ∃ a b c, (S.Val l a ∧ S.Val l b ∧ S.Val l c) ∧ (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
  S.Nadj l (0, u) a ∧ S.Nadj l (0, u) b ∧ S.Nadj l (0, u) c

/-- Every vertex of the core has two neighbours, and on a path `p₁ p₂ p₃ p₅` where `p₃ p₅` is an edge of the core, one of the
vertices `p₁`, `p₂`, `p₃` belongs to the core and has three neighbours. -/
structure Fine (S : Sch) (l : ℕ → ℕ) : Prop where
  hs : sym S.w S.m = true
  thr : ∀ i, i ≠ 0 → i < S.t.length → 1 ≤ l i → Thr S l i
  two : ∀ u < S.w, ∃ a b, (S.Val l a ∧ S.Val l b) ∧ a ≠ b ∧ S.Nadj l (0, u) a ∧ S.Nadj l (0, u) b
  path : ∀ u < S.w, ∀ v < S.w, adj S.m u v = true → Deg3 S l u ∨ ∀ c, S.Val l c → S.Nadj l (0, u) c → c ≠ (0, v) →
    ∃ y, c = (0, y) ∧ (Deg3 S l y ∨ ∀ d, S.Val l d → S.Nadj l (0, y) d → d ≠ (0, u) → ∃ y', d = (0, y') ∧ Deg3 S l y')

theorem Is.not_deg3 {g : ℕ × ℕ → V} (h : Is G S l g) {u : ℕ} (hu : S.Val l (0, u)) {p q : V}
    (H : ∀ y, G.Adj (g (0, u)) y → y = p ∨ y = q) : ¬ Deg3 S l u := by
  rintro ⟨a, b, c, ⟨va, vb, vc⟩, ⟨hab, hac, hbc⟩, na, nb, nc⟩
  have ea := H _ ((h.adj _ _ hu va).2 na)
  have eb := H _ ((h.adj _ _ hu vb).2 nb)
  have ec := H _ ((h.adj _ _ hu vc).2 nc)
  have := h.inj a b va vb
  have := h.inj a c va vc
  have := h.inj b c vb vc
  grind

/-- **Longer legs.** -/
theorem Is.of_leg {x z w : V} (hG : LegEnd G x z w) {g : ℕ × ℕ → {v // v ≠ x}} (h : Is (del G x) S l g) (F : Fine S l) :
    ∃ i g', Thr S l i ∧ Is G S (inc l i) g' := by
  obtain ⟨⟨i, j⟩, hv, hz⟩ := h.surj ⟨z, hG.xz.ne'⟩
  -- the vertex `z` has only one neighbour
  have one : ∀ b c, S.Val l b → S.Val l c → S.Nadj l (i, j) b → S.Nadj l (i, j) c → b = c := by
    have H : ∀ b, S.Val l b → S.Nadj l (i, j) b → (g b).1 = w := fun b hb nb => by
      have e : G.Adj (g (i, j)).1 (g b).1 := (h.adj _ _ hv hb).2 nb
      rw [hz] at e
      exact (hG.hz _ e).resolve_left (g b).2
    exact fun b c hb hc nb nc => h.inj _ _ hb hc (Subtype.ext ((H b hb nb).trans (H c hc nc).symm))
  have h0 := h.l0
  have hi : i ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, ⟨va, vb⟩, hab, na, nb⟩ := F.two j (h0 ▸ hv.2)
    exact hab (one a b va vb na nb)
  have t := F.thr i hi hv.1 (by have := hv.2; simp only at this; omega)
  obtain ⟨t1, t2, t3, t4, t5⟩ := id t
  have hj : j < l i := hv.2
  -- the previous vertex on the thread
  obtain ⟨b, hb, nb, eb⟩ : ∃ b, S.Val l b ∧ S.Nadj l (i, j) b ∧ b = S.pos l i j := by
    refine ⟨_, ?_, ?_, rfl⟩ <;> simp only [Sch.Val, Sch.Nadj, Sch.pos] <;> grind
  have hend : j + 1 = l i ∧ S.w ≤ S.en i := by
    by_contra hcon
    by_cases hlast : j + 1 = l i
    · have hc : S.Val l (0, S.en i) := ⟨by simp only; omega, by simp only; omega⟩
      have := one _ _ hb hc nb (Or.inr (Or.inr (Or.inl ⟨hi, rfl, Or.inr ⟨hlast, rfl⟩⟩)))
      rw [eb] at this; simp only [Sch.pos] at this; grind
    · have hc : S.Val l (i, j + 1) := ⟨t2, by simp only; omega⟩
      have := one _ _ hb hc nb (Or.inr (Or.inr (Or.inr ⟨hi, rfl, Or.inl rfl⟩)))
      rw [eb] at this; simp only [Sch.pos] at this; grind
  have pz : (i, j) = S.pos l i (l i) := by simp only [Sch.pos]; grind
  have pn : ∀ b, S.Val l b → b ≠ S.pos l i (l i + 1) := by
    rintro ⟨p, q⟩ hb e
    simp only [Sch.pos, Sch.Val] at e hb; grind
  refine ⟨i, _, t, h.insert F.hs t le_rfl (fun a b ha hb => ?_) (fun b hb => ?_)⟩
  · have : ¬ Pair S l i (l i) a b := by
      rintro (⟨-, h1⟩ | ⟨-, h1⟩)
      · exact pn b hb h1
      · exact pn a ha h1
    simp only [this, not_false_eq_true, and_true]; exact Iff.rfl
  · simp only [pn b hb, or_false]
    constructor
    · intro e
      rw [← pz]
      exact h.inj _ _ hb hv (Subtype.ext ((hG.hx _ e).trans (congrArg Subtype.val hz).symm))
    · rintro rfl
      rw [← pz, hz]; exact hG.xz

/-- An edge with a vertex outside of the core lies on a thread. -/
theorem edge_pos {a b : ℕ × ℕ} (hi : a.1 ≠ 0) (ha : S.Val l a) (hb : S.Val l b) (h : S.Nadj l a b) :
    ∃ k ≤ l a.1, Pair S l a.1 k a b := by
  obtain ⟨i, j⟩ := a
  obtain ⟨i', j'⟩ := b
  simp only [Sch.Val, Sch.Nadj] at *
  have : (i' = 0 ∧ j = 0 ∧ j' = S.st i) ∨ (i' = 0 ∧ j + 1 = l i ∧ j' = S.en i) ∨ (i' = i ∧ j + 1 = j') ∨ (i' = i ∧ j' + 1 = j) := by
    omega
  rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h1, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, by omega, Or.inr (by simp only [Sch.pos]; grind)⟩
  · exact ⟨j + 1, by omega, Or.inl (by simp only [Sch.pos]; grind)⟩
  · exact ⟨j + 1, by omega, Or.inl (by simp only [Sch.pos]; grind)⟩
  · exact ⟨j' + 1, by omega, Or.inr (by simp only [Sch.pos]; grind)⟩

/-- **Longer arcs.** -/
theorem Is.of_arc {p₀ p₁ p₂ p₃ p₄ p₅ : V} (hG : Run G p₀ p₁ p₂ p₃ p₄ p₅) {g : ℕ × ℕ → {v // v ≠ p₄}}
    (h : Is (contract G p₄ p₃ p₅) S l g) (F : Fine S l) : ∃ i g', Thr S l i ∧ Is G S (inc l i) g' := by
  obtain ⟨a, va, ha⟩ := h.surj ⟨p₃, hG.ne₃₄⟩
  obtain ⟨b, vb, hb⟩ := h.surj ⟨p₅, hG.ne₅₄⟩
  have h0 := h.l0
  have nab : S.Nadj l a b := by rw [← h.adj _ _ va vb, ha, hb]; exact hG.adj_new
  have nba : S.Nadj l b a := by rw [← nadj_comm F.hs h0 va vb]; exact nab
  -- the edge lies on a thread
  obtain ⟨i, k, t, hk, hp⟩ : ∃ i k, Thr S l i ∧ k ≤ l i ∧ Pair S l i k a b := by
    by_cases ha0 : a.1 = 0
    swap
    · obtain ⟨k, hk, hp⟩ := edge_pos ha0 va vb nab
      exact ⟨_, k, F.thr _ ha0 va.1 (by have := va.2; omega), hk, hp⟩
    by_cases hb0 : b.1 = 0
    swap
    · obtain ⟨k, hk, hp⟩ := edge_pos hb0 vb va nba
      exact ⟨_, k, F.thr _ hb0 vb.1 (by have := vb.2; omega), hk, hp.symm⟩
    exfalso
    obtain ⟨_, u⟩ := a
    obtain ⟨_, v⟩ := b
    simp only at ha0 hb0
    subst ha0; subst hb0
    have nd := hG.nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at nd
    have n5 := hG.n₅
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n5
    have huv : Granular.adj S.m u v = true := by simpa [Sch.Nadj] using nab
    have old : ∀ x y : {v // v ≠ p₄}, (contract G p₄ p₃ p₅).Adj x y → G.Adj x.1 y.1 ∨ (x.1 = p₃ ∧ y.1 = p₅) ∨ (x.1 = p₅ ∧ y.1 = p₃) :=
      fun x y e => e.2.imp id fun e => Sym2.eq_iff.1 e
    have n1 : ∀ y, (contract G p₄ p₃ p₅).Adj ⟨p₁, nd.1.2.2⟩ y → y.1 = p₀ ∨ y.1 = p₂ := fun y e => by
      rcases old _ _ e with e | ⟨e, -⟩ | ⟨e, -⟩
      · exact hG.h₁ _ e
      · exact (nd.1.2.1 e).elim
      · exact (n5.1 e.symm).elim
    have n2 : ∀ y, (contract G p₄ p₃ p₅).Adj ⟨p₂, nd.2.1.2⟩ y → y.1 = p₁ ∨ y.1 = p₃ := fun y e => by
      rcases old _ _ e with e | ⟨e, -⟩ | ⟨e, -⟩
      · exact hG.h₂ _ e
      · exact (nd.2.1.1 e).elim
      · exact (n5.2.1 e.symm).elim
    have n3 : ∀ y, (contract G p₄ p₃ p₅).Adj ⟨p₃, hG.ne₃₄⟩ y → y.1 = p₂ ∨ y.1 = p₅ := fun y e => by
      rcases old _ _ e with e | ⟨-, e⟩ | ⟨e, -⟩
      · exact Or.inl ((hG.h₃ _ e).resolve_right y.2)
      · exact Or.inr e
      · exact (n5.2.2.1 e.symm).elim
    have sub : ∀ {x : {v // v ≠ p₄}} {c : ℕ × ℕ} {p q : V} (hp : p ≠ p₄) (hq : q ≠ p₄), g c = x →
        (∀ y, (contract G p₄ p₃ p₅).Adj x y → y.1 = p ∨ y.1 = q) →
        ∀ y, (contract G p₄ p₃ p₅).Adj (g c) y → y = ⟨p, hp⟩ ∨ y = ⟨q, hq⟩ := by
      rintro x c p q hp hq rfl H y e
      exact (H y e).imp Subtype.ext Subtype.ext
    have h04 : p₀ ≠ p₄ := fun e => hG.n₀ (by simp [e])
    have d3 := h.not_deg3 va (sub nd.2.1.2 hG.ne₅₄ ha n3)
    obtain ⟨c, vc, hc⟩ := h.surj ⟨p₂, nd.2.1.2⟩
    have nac : S.Nadj l (0, u) c := by
      rw [← h.adj _ _ va vc, ha, hc]; exact ⟨fun e => nd.2.1.1 (congrArg Subtype.val e).symm, Or.inl hG.a₂.symm⟩
    have hcv : c ≠ (0, v) := by
      rintro rfl; rw [hb] at hc; exact n5.2.1 (congrArg Subtype.val hc)
    obtain ⟨y, rfl, hy⟩ := ((F.path u (h0 ▸ va.2) v (h0 ▸ vb.2) huv).resolve_left d3) c vc nac hcv
    have d2 := h.not_deg3 vc (sub nd.1.2.2 hG.ne₃₄ hc n2)
    obtain ⟨d, vd, hd⟩ := h.surj ⟨p₁, nd.1.2.2⟩
    have ncd : S.Nadj l (0, y) d := by
      rw [← h.adj _ _ vc vd, hc, hd]; exact ⟨fun e => nd.1.1 (congrArg Subtype.val e).symm, Or.inl hG.a₁.symm⟩
    have hdu : d ≠ (0, u) := by
      rintro rfl; rw [ha] at hd; exact nd.1.2.1 (congrArg Subtype.val hd).symm
    obtain ⟨y', rfl, hy'⟩ := (hy.resolve_left d2) d vd ncd hdu
    exact h.not_deg3 vd (sub h04 nd.2.1.2 hd n1) hy'
  have pab : (a = S.pos l i k ∧ b = S.pos l i (k + 1)) ∨ (b = S.pos l i k ∧ a = S.pos l i (k + 1)) := hp
  refine ⟨i, _, t, h.insert F.hs t hk (fun c d vc vd => ?_) (fun c vc => ?_)⟩
  · have e1 : Pair S l i k c d ↔ s((g c).1, (g d).1) = s(p₃, p₅) := by
      have hh : ∀ {c d x}, S.Val l c → S.Val l d → g d = x → ((g c).1 = x.1 ↔ c = d) := fun {c d x} hc hd e =>
        ⟨fun e' => h.inj _ _ hc hd ((Subtype.ext e').trans e.symm), fun e' => by rw [e', e]⟩
      rw [Sym2.eq_iff, hh vc va ha, hh vc vb hb, hh vd va ha, hh vd vb hb]
      simp only [Pair]
      grind
    rw [e1]
    constructor
    · refine fun e => ⟨⟨fun e' => e.ne (congrArg Subtype.val e'), Or.inl e⟩, fun e' => ?_⟩
      rcases Sym2.eq_iff.1 e' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2] at e; exact hG.not_adj e
      · rw [e1, e2] at e; exact hG.not_adj e.symm
    · exact fun e => e.1.2.resolve_right e.2
  · have e3 : (g c).1 = p₃ ↔ c = a := ⟨fun e => h.inj _ _ vc va ((Subtype.ext e).trans ha.symm), fun e => by rw [e, ha]⟩
    have e5 : (g c).1 = p₅ ↔ c = b := ⟨fun e => h.inj _ _ vc vb ((Subtype.ext e).trans hb.symm), fun e => by rw [e, hb]⟩
    have e4 : G.Adj p₄ (g c).1 ↔ c = a ∨ c = b := by
      rw [← e3, ← e5]
      refine ⟨hG.h₄ _, ?_⟩
      rintro (e | e) <;> rw [e]
      · exact hG.a₃.symm
      · exact hG.a₄
    rw [e4]
    grind

end Granular
