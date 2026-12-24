import Granular.SchemeGrow

/-!
# The condition `Fine`

For lengths of a given pattern the condition `Fine` can be computed.
-/

namespace Granular
variable {S : Sch}

/-- The thread `i` has the length zero if `p i = 0`, and at least the length `p i` otherwise. -/
def Fits (S : Sch) (p : List ℕ) (l : ℕ → ℕ) : Prop :=
  l 0 = S.w ∧ ∀ i, i ≠ 0 → i < S.t.length → (len p i = 0 → l i = 0) ∧ len p i ≤ l i

/-- The neighbours of the vertices of the core: `(0, v)` in the core, `(i, 0)` for the first and `(i, 1)` for the last vertex of the
thread `i`. -/
def nbs (S : Sch) (p : List ℕ) (u : ℕ) : List (ℕ × ℕ) :=
  ((List.range S.w).filter fun v => adj S.m u v).map (fun v => (0, v)) ++
  (((List.range S.t.length).filter fun i => i != 0 && (len p i != 0 && S.st i == u)).map (fun i => (i, 0)) ++
  ((List.range S.t.length).filter fun i => i != 0 && (len p i != 0 && S.en i == u)).map (fun i => (i, 1)))

/-- The name of a neighbour. -/
def nm (l : ℕ → ℕ) (x : ℕ × ℕ) : ℕ × ℕ := if x.1 ≠ 0 ∧ x.2 = 1 then (x.1, l x.1 - 1) else x

theorem mem_nbs {p : List ℕ} {u : ℕ} {x : ℕ × ℕ} : x ∈ nbs S p u ↔ (x.1 = 0 ∧ x.2 < S.w ∧ adj S.m u x.2 = true) ∨
    (x.1 ≠ 0 ∧ x.1 < S.t.length ∧ len p x.1 ≠ 0 ∧ ((x.2 = 0 ∧ S.st x.1 = u) ∨ (x.2 = 1 ∧ S.en x.1 = u))) := by
  obtain ⟨i, j⟩ := x
  simp only [nbs, List.mem_append, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Prod.mk.injEq]
  grind

def deg3 (S : Sch) (p : List ℕ) (u : ℕ) : Bool :=
  (nbs S p u).any fun x => (nbs S p u).any fun y => x != y && (nbs S p u).any fun z => x != z && y != z

def fine (S : Sch) (p : List ℕ) : Bool :=
  sym S.w S.m && (((List.range S.t.length).all fun i => i == 0 || (len p i == 0 || (decide (S.st i < S.w) &&
    (S.st i != S.en i || decide (2 ≤ len p i))))) &&
  (((List.range S.w).all fun u => (nbs S p u).any fun x => (nbs S p u).any fun y => x != y) &&
  (List.range S.w).all fun u => (List.range S.w).all fun v => !adj S.m u v || (deg3 S p u || (nbs S p u).all fun c => c == (0, v) ||
    (c.1 == 0 && (deg3 S p c.2 || (nbs S p c.2).all fun d => d == (0, u) || (d.1 == 0 && deg3 S p d.2))))))

theorem fine_spec {p : List ℕ} (ht : 0 < S.t.length) (h : fine S p = true) {l : ℕ → ℕ} (hl : Fits S p l) : Fine S l := by
  simp only [fine, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq, List.any_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨l0, hl⟩ := hl
  have h2' : ∀ i, i ≠ 0 → i < S.t.length → len p i ≠ 0 → S.st i < S.w ∧ (S.st i = S.en i → 2 ≤ len p i) := fun i hi hi' hp => by
    have := ((h2 i hi').resolve_left hi).resolve_left hp
    exact ⟨this.1, fun e => this.2.resolve_left fun h => h e⟩
  -- the names of the neighbours
  have sound : ∀ u x, x ∈ nbs S p u → S.Val l (nm l x) ∧ S.Nadj l (0, u) (nm l x) := by
    rintro u ⟨i, j⟩ hx
    rcases mem_nbs.1 hx with ⟨rfl, h, h'⟩ | ⟨hi, hi', hp, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · have : 0 < S.t.length := ht
      simp only [nm, Sch.Val, Sch.Nadj]; simp [this, l0, h, h']
    · have := hl i hi hi'
      simp only at hi hi' hp h
      simp only [nm, Sch.Val, Sch.Nadj]; simp [hi, hi', h]; omega
    · have := hl i hi hi'
      simp only at hi hi' hp h
      simp only [nm, Sch.Val, Sch.Nadj]; simp [hi, hi', h]; omega
  have inj : ∀ u x y, x ∈ nbs S p u → y ∈ nbs S p u → x ≠ y → nm l x ≠ nm l y := by
    rintro u ⟨i, j⟩ ⟨i', j'⟩ hx hy hxy
    rw [mem_nbs] at hx hy
    simp only at hx hy
    have := hl i
    have := h2' i
    clear h2 h2' h3 h4 hl sound
    simp only [nm]
    grind
  have complete : ∀ u c, S.Val l c → S.Nadj l (0, u) c → ∃ x ∈ nbs S p u, c = nm l x := by
    rintro u ⟨i, j⟩ hc hn
    simp only [Sch.Val, Sch.Nadj] at hc hn
    by_cases hi : i = 0
    · subst hi
      exact ⟨(0, j), mem_nbs.2 (Or.inl ⟨rfl, l0 ▸ hc.2, by simpa using hn⟩), by simp [nm]⟩
    · have := hl i hi hc.1
      have hp : len p i ≠ 0 := by omega
      have : (j = 0 ∧ u = S.st i) ∨ (j + 1 = l i ∧ u = S.en i) := by simpa [hi, Ne.symm hi] using hn
      rcases this with ⟨rfl, rfl⟩ | ⟨h, rfl⟩
      · exact ⟨(i, 0), mem_nbs.2 (Or.inr ⟨hi, hc.1, hp, Or.inl ⟨rfl, rfl⟩⟩), by simp [nm]⟩
      · exact ⟨(i, 1), mem_nbs.2 (Or.inr ⟨hi, hc.1, hp, Or.inr ⟨rfl, rfl⟩⟩), by simp [nm, hi]; omega⟩
  have deg : ∀ u, deg3 S p u = true → Deg3 S l u := by
    intro u hu
    simp only [deg3, List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hu
    obtain ⟨x, hx, y, hy, hxy, z, hz, hxz, hyz⟩ := hu
    exact ⟨_, _, _, ⟨(sound u x hx).1, (sound u y hy).1, (sound u z hz).1⟩, ⟨inj u x y hx hy hxy, inj u x z hx hz hxz,
      inj u y z hy hz hyz⟩, (sound u x hx).2, (sound u y hy).2, (sound u z hz).2⟩
  refine ⟨h1, fun i hi hi' hli => ?_, fun u hu => ?_, fun u hu v hv huv => ?_⟩
  · have := hl i hi hi'
    have hp : len p i ≠ 0 := by omega
    obtain ⟨a, b⟩ := h2' i hi hi' hp
    exact ⟨hi, hi', hli, a, fun e => (b e).trans this.2⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := h3 u hu
    exact ⟨_, _, ⟨(sound u x hx).1, (sound u y hy).1⟩, inj u x y hx hy hxy, (sound u x hx).2, (sound u y hy).2⟩
  · rcases (h4 u hu v hv).resolve_left (by simp [huv]) with h | h
    · exact Or.inl (deg u h)
    · refine Or.inr fun c hc hn hcv => ?_
      obtain ⟨⟨i, y⟩, hx, rfl⟩ := complete u c hc hn
      rcases h _ hx with e | ⟨e, h'⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact (hcv (by simp [nm])).elim
      · simp only at e; subst e
        refine ⟨y, by simp [nm], h'.imp (deg y) fun h' d hd hn' hdu => ?_⟩
        obtain ⟨⟨i, y'⟩, hx', rfl⟩ := complete y d hd hn'
        rcases h' _ hx' with e | ⟨e, h''⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact (hdu (by simp [nm])).elim
        · simp only at e; subst e
          exact ⟨y', by simp [nm], deg y' h''⟩

end Granular
