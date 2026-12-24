import Granular.SchemeCheck
import Granular.SchemeFine

/-!
# Families of graphs

`Fam` consists of a scheme, of least lengths of its threads and of certificates for small lengths. `Fam.good` and `Good.fam` compare
the graphs of families with the graphs that can be reduced to graphs in `baseGraphs`.
-/

namespace Granular
universe u v
variable {S : Sch}

deriving instance DecidableEq for Sch

/-- A scheme, the least lengths of its threads and certificates: for small lengths a pair `q` and the names of the vertices of
`gph q.1 q.2`. -/
structure Fam where
  S : Sch
  p : List ℕ
  c : List (List ℕ × (ℕ × ℕ) × List (ℕ × ℕ))

/-- `G` is a graph of the family `F`. -/
def Fam.Mem (F : Fam) {V : Type v} (G : SimpleGraph V) : Prop :=
  ∃ l g, (∀ i, i ≠ 0 → i < F.S.t.length → len F.p i ≤ l i) ∧ Is G F.S l g

/-- All lists whose entries are in the given lists satisfy `f`. -/
def boxAll : List (List ℕ) → (List ℕ → Bool) → Bool
  | [], f => f []
  | c :: cs, f => c.all fun x => boxAll cs fun L => f (x :: L)

theorem boxAll_spec {f : List ℕ → Bool} : ∀ {cs : List (List ℕ)}, boxAll cs f = true → ∀ L, List.Forall₂ (· ∈ ·) L cs → f L = true := by
  intro cs
  induction cs generalizing f with
  | nil => intro h L hL; cases hL; exact h
  | cons c cs ih =>
    intro h L hL
    cases hL with
    | cons h1 h2 => exact ih (List.all_eq_true.1 h _ h1) _ h2

/-- The longest threads of reduced graphs. -/
def cap (S : Sch) (i : ℕ) : ℕ := if S.w ≤ S.en i then 1 else 3

def Fam.check (F : Fam) : Bool :=
  decide (0 < F.S.t.length) && (((List.range F.S.t.length).all fun i => i == 0 || (decide (F.S.st i < F.S.w) && Nat.ble (len F.p i) (cap F.S i))) &&
  boxAll ((List.range F.S.t.length).map fun i => if i = 0 then [F.S.w] else (List.range (cap F.S i + 1)).filter fun x => Nat.ble (len F.p i) x)
    fun L => F.c.any fun c => c.1 == L && (baseGraphs.contains c.2.1 && isoCheck F.S L c.2.1 c.2.2))

/-- One vertex less on the thread `i`. -/
def less (l : ℕ → ℕ) (i : ℕ) : ℕ → ℕ := fun j => if j = i then l j - 1 else l j

theorem inc_less {l : ℕ → ℕ} {i : ℕ} (h : 1 ≤ l i) : inc (less l i) i = l := by
  funext j; simp only [inc, less]; split_ifs with hj
  · subst hj; omega
  · rfl

/-- **The graphs of the families can be reduced to graphs in `baseGraphs`.** -/
theorem Fam.good {F : Fam} (hF : F.check = true) : ∀ (n : ℕ) {V : Type v} {G : SimpleGraph V} {l : ℕ → ℕ} {g : ℕ × ℕ → V},
    ∑ i ∈ Finset.range F.S.t.length, l i = n → (∀ i, i ≠ 0 → i < F.S.t.length → len F.p i ≤ l i) → Is G F.S l g → Good G := by
  simp only [Fam.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Nat.ble_eq] at hF
  obtain ⟨h0, h1, h2⟩ := hF
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V G l g hn hl h
  -- one step
  have step : ∀ i, i ≠ 0 → i < F.S.t.length → cap F.S i < l i → ∀ (V' : Type v) (H : SimpleGraph V') g', Is H F.S (less l i) g' → Good H := by
    intro i hi hi' hc V' H g' hH
    refine ih _ ?_ rfl (fun j hj hj' => ?_) hH
    · rw [← hn]
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_range.2 hi', ?_⟩
      · simp only [less]; split_ifs <;> omega
      · simp only [less, ite_true]; omega
    · have := ((h1 j hj').resolve_left hj).2
      have := hl j hj hj'
      simp only [less]; split_ifs with e
      · subst e; omega
      · exact this
  by_cases hbig : ∃ i, i ≠ 0 ∧ i < F.S.t.length ∧ cap F.S i < l i
  · obtain ⟨i, hi, hi', hc⟩ := hbig
    have hs := step i hi hi' hc
    have hst := ((h1 i hi').resolve_left hi).1
    have e : inc (less l i) i = l := inc_less (by omega)
    rw [← e] at h
    have hd : less l i i = l i - 1 := by simp [less]
    by_cases hleg : F.S.w ≤ F.S.en i
    · have hc' : cap F.S i = 1 := by simp [cap, hleg]
      exact h.good_leg ⟨hi, hi', by omega, hst, fun e => by omega⟩ hleg hs
    · have hc' : cap F.S i = 3 := by simp [cap, hleg]
      exact h.good_arc ⟨hi, hi', by omega, hst, fun e => by omega⟩ (by omega) (by omega) hs
  · push Not at hbig
    -- small lengths
    have hL : ∀ i < F.S.t.length, l i = len ((List.range F.S.t.length).map l) i := fun i hi => by simp [len, hi]
    have := boxAll_spec h2 ((List.range F.S.t.length).map l) (by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro i hi
      have hi := List.mem_range.1 hi
      by_cases hi0 : i = 0
      · subst hi0; simp [h.l0]
      · have := hbig i hi0 hi
        have := hl i hi0 hi
        simp [hi0]; omega)
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at this
    obtain ⟨c, -, -, hc, hiso⟩ := this
    obtain ⟨f⟩ := (isoCheck_spec hiso).iso (h.congr h0 hL)
    exact Good.base _ hc f

/-! ### The converse -/

def patCheck (F : List Fam) (P : List (Sch × List ℕ)) (C : List ((ℕ × ℕ) × (Sch × List ℕ) × List ℕ × List (ℕ × ℕ))) : Bool :=
  (P.all fun p => (Nat.blt 0 p.1.t.length && fine p.1 p.2) && F.any fun f => f.S == p.1 && (List.range p.1.t.length).all fun i => Nat.ble (len f.p i) (len p.2 i)) &&
  baseGraphs.all fun q => Nat.blt 0 q.1 && C.any fun c => c.1 == q && (P.contains c.2.1 && (isoCheck c.2.1.1 c.2.2.1 q c.2.2.2 &&
    (List.range c.2.1.1.t.length).all fun i => i == 0 || ((len c.2.1.2 i != 0 || len c.2.2.1 i == 0) && Nat.ble (len c.2.1.2 i) (len c.2.2.1 i))))

theorem Fits.inc {p : List ℕ} {l : ℕ → ℕ} {i : ℕ} (h : Fits S p l) (t : Thr S l i) : Fits S p (inc l i) := by
  refine ⟨(inc_zero t.ne).trans h.1, fun j hj hj' => ?_⟩
  have := h.2 j hj hj'
  have := t.one
  simp only [Granular.inc]; split_ifs with e
  · subst e; omega
  · assumption

/-- **The graphs that can be reduced to graphs in `baseGraphs` belong to the families.** -/
theorem Good.fam {F : List Fam} {P : List (Sch × List ℕ)} {C : List ((ℕ × ℕ) × (Sch × List ℕ) × List ℕ × List (ℕ × ℕ))}
    (hc : patCheck F P C = true) {V : Type v} {G : SimpleGraph V} (h : Good G) : ∃ f ∈ F, f.Mem G := by
  simp only [patCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, List.mem_range, List.contains_iff_mem,
    Bool.or_eq_true, bne_iff_ne, ne_eq, Nat.ble_eq, Cx.blt_iff] at hc
  obtain ⟨hP, hB⟩ := hc
  have key : ∃ p ∈ P, ∃ l g, Fits p.1 p.2 l ∧ Is G p.1 l g := by
    induction h with
    | base q hq f =>
      obtain ⟨h0, c, -, rfl, hc, hiso, hl⟩ := hB q hq
      have hs := isoCheck_spec hiso
      obtain ⟨g, hg⟩ := hs.is h0 f
      refine ⟨_, hc, _, g, ⟨hs.l0, fun i hi hi' => ?_⟩, hg⟩
      have := (hl i hi').resolve_left hi
      tauto
    | leg h _ ih =>
      obtain ⟨p, hp, l, g, hl, hg⟩ := ih
      obtain ⟨i, g', t, hg'⟩ := hg.of_leg h (fine_spec (hP p hp).1.1 (hP p hp).1.2 hl)
      exact ⟨p, hp, _, g', hl.inc t, hg'⟩
    | arc h _ ih =>
      obtain ⟨p, hp, l, g, hl, hg⟩ := ih
      obtain ⟨i, g', t, hg'⟩ := hg.of_arc h (fine_spec (hP p hp).1.1 (hP p hp).1.2 hl)
      exact ⟨p, hp, _, g', hl.inc t, hg'⟩
  obtain ⟨p, hp, l, g, hl, hg⟩ := key
  obtain ⟨f, hf, e, hle⟩ := (hP p hp).2
  refine ⟨f, hf, l, g, fun i hi hi' => ?_, e ▸ hg⟩
  rw [e] at hi'
  exact (hle i hi').trans (hl.2 i hi hi').2

end Granular
