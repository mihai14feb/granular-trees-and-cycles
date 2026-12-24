import Granular.Forest
import Mathlib.Data.Nat.Bitwise

/-!
# Complexes of words and their monomials

A word is a list of letters: vertices `V p`, edges `E a b` and cones `C w`. Its complex has a basis of monomials, which are
coded by bit masks. This file computes the differential of a monomial.
-/

namespace Granular
universe u
variable {K : Type u} [Field K]

/-- The letters of a word. -/
inductive Lt
  | C (w : ℕ)
  | E (a b : ℕ)
  | V (p : ℕ)

/-- The letter is odd. Cones are even. -/
def Lt.odd : Lt → Bool
  | .C _ => false
  | _ => true

/-- The degree of the letter. -/
def Lt.dg : Lt → ℕ
  | .C _ => 0
  | _ => 1

/-- The weight of the letter. -/
def Lt.w : Lt → ℕ → ℤ
  | .C w => Pi.single w 1
  | .E a b => Pi.single a 1 + Pi.single b 1
  | .V p => Pi.single p 1

namespace Cx

/-- The complex with one more letter. -/
def ap : Lt → Cx K ℕ → Cx K ℕ
  | .C w, X => X.cone w
  | .E a b, X => X.addEdge a b
  | .V p, X => X.addVertex p

/-- The complex of a word. The first letter is the outermost one. -/
noncomputable def wd (K : Type u) [Field K] : List Lt → Cx K ℕ
  | [] => pt
  | l :: L => ap l (wd K L)

section one_letter
variable (l : Lt) (X : Cx K ℕ)

/-- The part without the letter. -/
def i0 : X.M →ₗ[K] (ap l X).M := match l with
  | .C _ => LinearMap.inl K X.M X.M
  | .E _ _ => LinearMap.inl K X.M X.M
  | .V _ => LinearMap.inl K X.M X.M

/-- The part with the letter. -/
def i1 : X.M →ₗ[K] (ap l X).M := match l with
  | .C _ => LinearMap.inr K X.M X.M
  | .E _ _ => LinearMap.inr K X.M X.M
  | .V _ => LinearMap.inr K X.M X.M

def p0 : (ap l X).M →ₗ[K] X.M := match l with
  | .C _ => LinearMap.fst K X.M X.M
  | .E _ _ => LinearMap.fst K X.M X.M
  | .V _ => LinearMap.fst K X.M X.M

def p1 : (ap l X).M →ₗ[K] X.M := match l with
  | .C _ => LinearMap.snd K X.M X.M
  | .E _ _ => LinearMap.snd K X.M X.M
  | .V _ => LinearMap.snd K X.M X.M

theorem split (z : (ap l X).M) : i0 l X (p0 l X z) + i1 l X (p1 l X z) = z := by
  cases l <;> obtain ⟨m, n⟩ := z <;> exact Prod.ext (add_zero _) (zero_add _)

@[simp] theorem p0_i0 (m : X.M) : p0 l X (i0 l X m) = m := by cases l <;> rfl
@[simp] theorem p1_i0 (m : X.M) : p1 l X (i0 l X m) = 0 := by cases l <;> rfl
@[simp] theorem p0_i1 (m : X.M) : p0 l X (i1 l X m) = 0 := by cases l <;> rfl
@[simp] theorem p1_i1 (m : X.M) : p1 l X (i1 l X m) = m := by cases l <;> rfl

/-- The sign given by a parity. -/
def sc (K : Type u) [Field K] (b : Bool) : K := bif b then -1 else 1

theorem sc_xor (a b : Bool) : sc K (a ^^ b) = sc K a * sc K b := by cases a <;> cases b <;> simp [sc]
theorem sc_ne (b : Bool) : sc K b ≠ 0 := by cases b <;> simp [sc]

/-- The new term of the differential. -/
def new : X.M →ₗ[K] X.M := match l with
  | .C w => X.ann w
  | .E a b => X.ann a ∘ₗ X.ann b
  | .V _ => 0

theorem d_i0 (m : X.M) : (ap l X).d (i0 l X m) = i0 l X (X.d m) + i1 l X (new l X m) := by
  cases l with
  | C w => change (X.cone w).d ((m, 0) : X.M × X.M) = ((X.d m, 0) : X.M × X.M) + ((0, X.ann w m) : X.M × X.M); simp
  | E a b =>
    change (X.addEdge a b).d ((m, 0) : X.M × X.M) = ((X.d m, 0) : X.M × X.M) + ((0, X.ann a (X.ann b m)) : X.M × X.M); simp
  | V p => change (X.addVertex p).d ((m, 0) : X.M × X.M) = ((X.d m, 0) : X.M × X.M) + ((0, 0) : X.M × X.M); simp

theorem d_i1 (m : X.M) : (ap l X).d (i1 l X m) = sc K l.odd • i1 l X (X.d m) := by
  cases l with
  | C w => change (X.cone w).d ((0, m) : X.M × X.M) = (1 : K) • ((0, X.d m) : X.M × X.M); simp
  | E a b => change (X.addEdge a b).d ((0, m) : X.M × X.M) = (-1 : K) • ((0, X.d m) : X.M × X.M); simp
  | V p => change (X.addVertex p).d ((0, m) : X.M × X.M) = (-1 : K) • ((0, X.d m) : X.M × X.M); simp

theorem ann_i0 {v : ℕ} (h : ∀ p, l = .V p → v ≠ p) (m : X.M) : (ap l X).ann v (i0 l X m) = i0 l X (X.ann v m) := by
  cases l with
  | C w => change (X.cone w).ann v ((m, 0) : X.M × X.M) = ((X.ann v m, 0) : X.M × X.M); simp
  | E a b => change (X.addEdge a b).ann v ((m, 0) : X.M × X.M) = ((X.ann v m, 0) : X.M × X.M); simp
  | V p =>
    change (X.addVertex p).ann v ((m, 0) : X.M × X.M) = ((X.ann v m, 0) : X.M × X.M)
    rw [addVertex_ann_ne X p m 0 (h p rfl)]; simp

theorem ann_i1 {v : ℕ} (h : ∀ p, l = .V p → v ≠ p) (m : X.M) :
    (ap l X).ann v (i1 l X m) = sc K l.odd • i1 l X (X.ann v m) := by
  cases l with
  | C w => change (X.cone w).ann v ((0, m) : X.M × X.M) = (1 : K) • ((0, X.ann v m) : X.M × X.M); simp
  | E a b => change (X.addEdge a b).ann v ((0, m) : X.M × X.M) = (-1 : K) • ((0, X.ann v m) : X.M × X.M); simp
  | V p =>
    change (X.addVertex p).ann v ((0, m) : X.M × X.M) = (-1 : K) • ((0, X.ann v m) : X.M × X.M)
    rw [addVertex_ann_ne X p 0 m (h p rfl)]; simp

theorem ann_V0 (p : ℕ) (m : X.M) : (ap (.V p) X).ann p (i0 (.V p) X m) = 0 :=
  (addVertex_ann_self X p m 0)
theorem ann_V1 (p : ℕ) (m : X.M) : (ap (.V p) X).ann p (i1 (.V p) X m) = i0 (.V p) X m :=
  (addVertex_ann_self X p 0 m)

theorem mem_ap {μ : ℕ → ℤ} {k : ℤ} {z : (ap l X).M} :
    z ∈ (ap l X).W μ k ↔ p0 l X z ∈ X.W μ k ∧ p1 l X z ∈ X.W (μ - l.w) (k - l.dg) := by
  cases l with
  | C w => simp only [Lt.dg, Nat.cast_zero, sub_zero]; exact Iff.rfl
  | E a b => simp only [Lt.dg, Nat.cast_one, Lt.w, ← sub_sub]; exact Iff.rfl
  | V p => simp only [Lt.dg, Nat.cast_one]; exact Iff.rfl

end one_letter

section words
variable (l : Lt) (L : List Lt)

/-- `i0`, `i1`, `p0`, `p1` for words. -/
noncomputable def j0 : (wd K L).M →ₗ[K] (wd K (l :: L)).M := i0 l (wd K L)
noncomputable def j1 : (wd K L).M →ₗ[K] (wd K (l :: L)).M := i1 l (wd K L)
noncomputable def q0 : (wd K (l :: L)).M →ₗ[K] (wd K L).M := p0 l (wd K L)
noncomputable def q1 : (wd K (l :: L)).M →ₗ[K] (wd K L).M := p1 l (wd K L)

theorem j_split (z : (wd K (l :: L)).M) : j0 l L (q0 l L z) + j1 l L (q1 l L z) = z := split l _ z
@[simp] theorem q0_j0 (m : (wd K L).M) : q0 l L (j0 l L m) = m := p0_i0 l _ m
@[simp] theorem q1_j0 (m : (wd K L).M) : q1 l L (j0 l L m) = 0 := p1_i0 l _ m
@[simp] theorem q0_j1 (m : (wd K L).M) : q0 l L (j1 l L m) = 0 := p0_i1 l _ m
@[simp] theorem q1_j1 (m : (wd K L).M) : q1 l L (j1 l L m) = m := p1_i1 l _ m
theorem d_j0 (m : (wd K L).M) : (wd K (l :: L)).d (j0 l L m) = j0 l L ((wd K L).d m) + j1 l L (new l (wd K L) m) := d_i0 l _ m
theorem d_j1 (m : (wd K L).M) : (wd K (l :: L)).d (j1 l L m) = sc K l.odd • j1 l L ((wd K L).d m) := d_i1 l _ m
theorem ann_j0 {v : ℕ} (h : ∀ p, l = .V p → v ≠ p) (m : (wd K L).M) :
    (wd K (l :: L)).ann v (j0 l L m) = j0 l L ((wd K L).ann v m) := ann_i0 l _ h m
theorem ann_j1 {v : ℕ} (h : ∀ p, l = .V p → v ≠ p) (m : (wd K L).M) :
    (wd K (l :: L)).ann v (j1 l L m) = sc K l.odd • j1 l L ((wd K L).ann v m) := ann_i1 l _ h m
theorem ann_jV0 (p : ℕ) (m : (wd K L).M) : (wd K (.V p :: L)).ann p (j0 (.V p) L m) = 0 := ann_V0 _ p m
theorem ann_jV1 (p : ℕ) (m : (wd K L).M) : (wd K (.V p :: L)).ann p (j1 (.V p) L m) = j0 (.V p) L m := ann_V1 _ p m
theorem mem_wd {μ : ℕ → ℤ} {k : ℤ} {z : (wd K (l :: L)).M} :
    z ∈ (wd K (l :: L)).W μ k ↔ q0 l L z ∈ (wd K L).W μ k ∧ q1 l L z ∈ (wd K L).W (μ - l.w) (k - l.dg) := mem_ap l _
end words

/-- The monomial with the mask `m`; bit `i` is for the first letter. -/
noncomputable def mn (K : Type u) [Field K] : (L : List Lt) → ℕ → ℕ → (wd K L).M
  | [], _, _ => (1 : K)
  | l :: L, i, m => if m.testBit i then j1 l L (mn K L (i + 1) m) else j0 l L (mn K L (i + 1) m)

/-- The coefficient of a monomial. -/
noncomputable def cf (K : Type u) [Field K] : (L : List Lt) → ℕ → ℕ → (wd K L).M →ₗ[K] K
  | [], _, _ => LinearMap.id
  | l :: L, i, m => if m.testBit i then cf K L (i + 1) m ∘ₗ q1 l L else cf K L (i + 1) m ∘ₗ q0 l L

theorem mn_t {l : Lt} {L : List Lt} {i m : ℕ} (h : m.testBit i = true) :
    mn K (l :: L) i m = j1 l L (mn K L (i + 1) m) := by rw [mn]; exact ite_eq_left h
theorem mn_f {l : Lt} {L : List Lt} {i m : ℕ} (h : m.testBit i = false) :
    mn K (l :: L) i m = j0 l L (mn K L (i + 1) m) := by rw [mn]; exact ite_eq_right (by rw [h]; exact Bool.false_ne_true)
theorem cf_t {l : Lt} {L : List Lt} {i m : ℕ} (h : m.testBit i = true) (z : (wd K (l :: L)).M) :
    cf K (l :: L) i m z = cf K L (i + 1) m (q1 l L z) := by
  have : cf K (l :: L) i m = cf K L (i + 1) m ∘ₗ q1 l L := by rw [cf]; exact ite_eq_left h
  rw [this]; rfl
theorem cf_f {l : Lt} {L : List Lt} {i m : ℕ} (h : m.testBit i = false) (z : (wd K (l :: L)).M) :
    cf K (l :: L) i m z = cf K L (i + 1) m (q0 l L z) := by
  have : cf K (l :: L) i m = cf K L (i + 1) m ∘ₗ q0 l L := by
    rw [cf]; exact ite_eq_right (by rw [h]; exact Bool.false_ne_true)
  rw [this]; rfl

theorem mn_congr : ∀ (L : List Lt) {i m m' : ℕ}, (∀ j, i ≤ j → m.testBit j = m'.testBit j) → mn K L i m = mn K L i m'
  | [], _, _, _, _ => rfl
  | l :: L, i, m, m', h => by
    rw [mn, mn, h i le_rfl, mn_congr L fun j hj => h j (by omega)]

theorem cf_mn_self : ∀ (L : List Lt) (i m : ℕ), cf K L i m (mn K L i m) = 1
  | [], _, _ => rfl
  | l :: L, i, m => by
    cases h : m.testBit i
    · rw [mn_f h]; exact (cf_f h _).trans (by rw [q0_j0, cf_mn_self L])
    · rw [mn_t h]; exact (cf_t h _).trans (by rw [q1_j1, cf_mn_self L])

theorem cf_mn_ne : ∀ (L : List Lt) {i a m : ℕ}, (∃ j, i ≤ j ∧ j < i + L.length ∧ a.testBit j ≠ m.testBit j) →
    cf K L i a (mn K L i m) = 0
  | [], _, _, _, h => by obtain ⟨j, h1, h2, -⟩ := h; simp at h2; omega
  | l :: L, i, a, m, h => by
    obtain ⟨j, h1, h2, h3⟩ := h
    by_cases e : a.testBit i = m.testBit i
    · have hj : j ≠ i := fun h => h3 (h ▸ e)
      have := cf_mn_ne L (i := i + 1) (a := a) (m := m) ⟨j, by omega, by simp at h2; omega, h3⟩
      cases h : m.testBit i
      · rw [mn_f h]; exact (cf_f (e.trans h) _).trans (by rw [q0_j0, this])
      · rw [mn_t h]; exact (cf_t (e.trans h) _).trans (by rw [q1_j1, this])
    · cases h : m.testBit i
      · rw [mn_f h]; exact (cf_t (by simpa [h] using e) _).trans (by rw [q1_j0, map_zero])
      · rw [mn_t h]; exact (cf_f (by simpa [h] using e) _).trans (by rw [q0_j1, map_zero])

/-- Masks with `L.length` bits are different monomials. -/
theorem cf_mn {L : List Lt} {a m : ℕ} (ha : a < 2 ^ L.length) (hm : m < 2 ^ L.length) :
    cf K L 0 a (mn K L 0 m) = if m = a then 1 else 0 := by
  split_ifs with h
  · rw [h, cf_mn_self]
  · refine cf_mn_ne L ?_
    by_contra hc
    push Not at hc
    refine h (Nat.eq_of_testBit_eq fun j => ?_)
    by_cases hj : j < L.length
    · exact (hc j (Nat.zero_le _) (by omega)).symm
    · have : 2 ^ L.length ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-! ### The differential of a monomial -/

/-- The letter is `V v`. -/
def _root_.Granular.Lt.isV (v : ℕ) : Lt → Bool
  | .V p => Nat.beq v p
  | _ => false

theorem _root_.Granular.Lt.isV_iff {v : ℕ} {l : Lt} : Lt.isV v l = true ↔ l = .V v := by
  cases l with
  | V p => exact ⟨fun h => by rw [Nat.eq_of_beq_eq_true h], fun h => by cases h; exact Nat.beq_refl v⟩
  | _ => simp [Lt.isV]

/-- Record the position `i` of an odd letter. -/
def push (l : Lt) (i : ℕ) (ps : List ℕ) : List ℕ := bif l.odd then i :: ps else ps

/-- The position of the letter `V v`, and the positions of the odd letters before it. -/
def pos : List Lt → ℕ → ℕ → Option (ℕ × List ℕ)
  | [], _, _ => none
  | l :: L, i, v => bif Lt.isV v l then some (i, []) else (pos L (i + 1) v).map fun q => (q.1, push l i q.2)

/-- The parity of the bits of `m` at the given positions. -/
def par (ps : List ℕ) (m : ℕ) : Bool := ps.foldr (fun p b => m.testBit p ^^ b) false

theorem sc_par_push (l : Lt) (i : ℕ) (ps : List ℕ) (m : ℕ) :
    sc K (par (push l i ps) m) = (if m.testBit i then sc K l.odd else 1) * sc K (par ps m) := by
  cases h : l.odd <;> cases h' : m.testBit i <;> simp [push, h, par, h', sc]
  cases List.foldr (fun p b => m.testBit p ^^ b) false ps <;> simp

theorem bit_flip_ne (m : ℕ) {q j : ℕ} (h : q ≠ j) : (m ^^^ 2 ^ q).testBit j = m.testBit j := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false h, Bool.xor_false]

theorem bit_flip (m q j : ℕ) : (m ^^^ 2 ^ q).testBit j = (m.testBit j ^^ decide (q = j)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]

/-- The value of the contraction with `v` on a monomial. -/
noncomputable def annv (K : Type u) [Field K] (L : List Lt) (i : ℕ) (m : ℕ) : Option (ℕ × List ℕ) → (wd K L).M
  | none => 0
  | some (q, ps) => if m.testBit q then sc K (par ps m) • mn K L i (m ^^^ 2 ^ q) else 0

theorem pos_ge : ∀ (L : List Lt) {i v q : ℕ} {ps : List ℕ}, pos L i v = some (q, ps) → i ≤ q ∧ q < i + L.length
  | [], _, _, _, _, h => by simp [pos] at h
  | l :: L, i, v, q, ps, h => by
    rw [pos] at h
    cases hv : Lt.isV v l
    · rw [hv, Bool.cond_false, Option.map_eq_some_iff] at h
      obtain ⟨⟨q', ps'⟩, h1, h2⟩ := h
      have := pos_ge L h1
      simp only [Prod.mk.injEq] at h2
      simp only [List.length_cons]; omega
    · rw [hv, Bool.cond_true] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      simp only [List.length_cons]; omega

theorem ann_mn : ∀ (L : List Lt) (i m v : ℕ), (wd K L).ann v (mn K L i m) = annv K L i m (pos L i v)
  | [], _, _, _ => rfl
  | l :: L, i, m, v => by
    have ih := ann_mn L (i + 1) m v
    cases hv : Lt.isV v l
    · have hne : ∀ p, l = .V p → v ≠ p := by
        rintro p hp rfl; rw [Lt.isV_iff.2 hp] at hv; exact Bool.noConfusion hv
      rw [pos, hv, Bool.cond_false]
      cases hp : pos L (i + 1) v with
      | none =>
        rw [hp] at ih
        change _ = (0 : (wd K (l :: L)).M)
        cases hi : m.testBit i
        · rw [mn_f hi]; exact (ann_j0 l L hne _).trans (by rw [ih, annv, map_zero])
        · rw [mn_t hi]; exact (ann_j1 l L hne _).trans (by rw [ih, annv, map_zero, smul_zero])
      | some a =>
        obtain ⟨q, ps⟩ := a
        rw [hp] at ih
        have hq := (pos_ge L hp).1
        have hb : (m ^^^ 2 ^ q).testBit i = m.testBit i := bit_flip_ne m (by omega)
        change _ = annv K (l :: L) i m (some (q, push l i ps))
        rw [annv, sc_par_push]
        rw [annv] at ih
        cases hi : m.testBit i
        · rw [mn_f hi, mn_f (hb.trans hi)]
          refine (ann_j0 l L hne _).trans ?_
          rw [ih]
          cases hm : m.testBit q
          · simp only [Bool.false_eq_true, ite_false, map_zero]
          · simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, map_smul]
        · rw [mn_t hi, mn_t (hb.trans hi)]
          refine (ann_j1 l L hne _).trans ?_
          rw [ih]
          cases hm : m.testBit q
          · simp only [Bool.false_eq_true, ite_false, map_zero, smul_zero]
          · simp only [ite_true, map_smul, smul_smul]
    · obtain rfl := Lt.isV_iff.1 hv
      rw [pos, hv, Bool.cond_true, annv]
      cases hi : m.testBit i
      · rw [mn_f hi]
        simp only [Bool.false_eq_true, ite_false]; exact ann_jV0 L _ _
      · rw [mn_t hi, mn_f (by rw [bit_flip, hi]; simp)]
        refine (ann_jV1 L _ _).trans ?_
        rw [mn_congr L (m := m) (m' := m ^^^ 2 ^ i) fun j hj => (bit_flip_ne m (by omega)).symm]
        exact (one_smul K (j0 (Lt.V v) L (mn K L (i + 1) (m ^^^ 2 ^ i)))).symm

/-- One term of the differential: it occurs for the monomials `m` with `m &&& t = n`, and gives the monomial `m ^^^ t`. The
sign is the parity of the bits of `m` in `p₁` and of the bits of `m` without `b` in `p₂`. -/
structure Row where
  t : ℕ
  n : ℕ
  p₁ : List ℕ
  p₂ : List ℕ
  b : ℕ

/-- The sign of a term. -/
def Row.sg (r : Row) (m : ℕ) : Bool := par r.p₁ m ^^ par r.p₂ (m ^^^ 2 ^ r.b)

/-- The term occurs. -/
def Row.on (r : Row) (m : ℕ) : Bool := Nat.beq (m &&& r.t) r.n

def Row.push (l : Lt) (i : ℕ) (r : Row) : Row := { r with p₁ := Cx.push l i r.p₁ }

/-- The terms of the first letter. -/
def newRow (L : List Lt) (i : ℕ) : Lt → List Row
  | .V _ => []
  | .C w => match pos L (i + 1) w with
    | none => []
    | some (q, ps) => [⟨2 ^ i ||| 2 ^ q, 2 ^ q, ps, [], 0⟩]
  | .E a b => match pos L (i + 1) b, pos L (i + 1) a with
    | some (q, ps), some (q', ps') => bif Nat.beq q q' then [] else [⟨2 ^ i ||| (2 ^ q ||| 2 ^ q'), 2 ^ q ||| 2 ^ q', ps, ps', q⟩]
    | _, _ => []

/-- All terms of the differential. -/
def rows : List Lt → ℕ → List Row
  | [], _ => []
  | l :: L, i => newRow L i l ++ (rows L (i + 1)).map (Row.push l i)

/-- The value of a term on a monomial. -/
noncomputable def tm (K : Type u) [Field K] (L : List Lt) (i m : ℕ) (r : Row) : (wd K L).M :=
  if r.on m then sc K (r.sg m) • mn K L i (m ^^^ r.t) else 0

theorem on_iff {r : Row} {m : ℕ} : r.on m = true ↔ m &&& r.t = r.n :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by rw [Row.on, h]; exact Nat.beq_refl _⟩

theorem on_two {i q q' m : ℕ} (h1 : i ≠ q) (h2 : i ≠ q') :
    m &&& (2 ^ i ||| (2 ^ q ||| 2 ^ q')) = (2 ^ q ||| 2 ^ q') ↔ m.testBit i = false ∧ m.testBit q = true ∧ m.testBit q' = true := by
  constructor
  · intro h
    have key : ∀ j, (m &&& (2 ^ i ||| (2 ^ q ||| 2 ^ q'))).testBit j = (2 ^ q ||| 2 ^ q').testBit j := fun j => by rw [h]
    refine ⟨?_, ?_, ?_⟩
    · have := key i; simpa [Nat.testBit_two_pow, h1.symm, h2.symm] using this
    · have := key q; simpa [Nat.testBit_two_pow] using this
    · have := key q'; simpa [Nat.testBit_two_pow] using this
  · rintro ⟨h3, h4, h5⟩
    refine Nat.eq_of_testBit_eq fun j => ?_
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases e1 : i = j
    · subst e1; simp [h3, h1.symm, h2.symm]
    · by_cases e2 : q = j
      · subst e2; simp [h4]
      · by_cases e3 : q' = j
        · subst e3; simp [h5]
        · simp [e1, e2, e3]

theorem new_mn (l : Lt) (L : List Lt) {i m : ℕ} (hi : m.testBit i = false) :
    j1 l L (new l (wd K L) (mn K L (i + 1) m)) = ((newRow L i l).map (tm K (l :: L) i m)).sum := by
  cases l with
  | V p => simp [new, newRow]
  | C w =>
    change j1 (.C w) L ((wd K L).ann w (mn K L (i + 1) m)) = _
    rw [ann_mn, newRow]
    cases hp : pos L (i + 1) w with
    | none => simp [annv]
    | some a =>
      obtain ⟨q, ps⟩ := a
      have hq := (pos_ge L hp).1
      have hq' : i ≠ q := by omega
      have on := on_two (m := m) hq' hq'
      rw [Nat.or_self, and_self] at on
      rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, annv, tm]
      cases hm : m.testBit q
      · have : Row.on ⟨2 ^ i ||| 2 ^ q, 2 ^ q, ps, [], 0⟩ m = false := by
          rw [← Bool.not_eq_true, on_iff, on, hm]; simp
        rw [this]; simp
      · have : Row.on ⟨2 ^ i ||| 2 ^ q, 2 ^ q, ps, [], 0⟩ m = true := by rw [on_iff, on]; exact ⟨hi, hm⟩
        rw [this]
        have ht : (m ^^^ (2 ^ i ||| 2 ^ q)).testBit i = true := by
          simp [Nat.testBit_two_pow, hi]
        rw [mn_t ht, ite_eq_left rfl, map_smul]
        refine Eq.trans ?_ (ite_eq_left rfl).symm
        have hsg : Row.sg ⟨2 ^ i ||| 2 ^ q, 2 ^ q, ps, [], 0⟩ m = par ps m := by simp [Row.sg, par]
        rw [hsg, mn_congr L (m := m ^^^ 2 ^ q) (m' := m ^^^ (2 ^ i ||| 2 ^ q)) fun j hj => by
          have : i ≠ j := by omega
          simp [Nat.testBit_two_pow, this]]
  | E a b =>
    change j1 (.E a b) L ((wd K L).ann a ((wd K L).ann b (mn K L (i + 1) m))) = _
    rw [ann_mn, newRow]
    cases hp : pos L (i + 1) b with
    | none => simp [annv]
    | some x =>
      obtain ⟨q, ps⟩ := x
      rw [annv]
      cases hp' : pos L (i + 1) a with
      | none =>
        simp only [List.map_nil, List.sum_nil]
        split_ifs
        · rw [map_smul, ann_mn, hp']; simp [annv]
        · simp
      | some x' =>
        obtain ⟨q', ps'⟩ := x'
        have hq := (pos_ge L hp).1
        have hq' := (pos_ge L hp').1
        have h1 : i ≠ q := by omega
        have h2 : i ≠ q' := by omega
        have on := on_two (m := m) h1 h2
        change _ = List.sum (List.map _ (bif Nat.beq q q' then [] else _))
        cases hqq : Nat.beq q q'
        · have hne : q ≠ q' := by rintro rfl; rw [Nat.beq_refl] at hqq; exact Bool.noConfusion hqq
          rw [Bool.cond_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tm]
          have hb : (m ^^^ 2 ^ q).testBit q' = m.testBit q' := bit_flip_ne m hne
          cases hm : m.testBit q
          · have : Row.on ⟨2 ^ i ||| (2 ^ q ||| 2 ^ q'), 2 ^ q ||| 2 ^ q', ps, ps', q⟩ m = false := by
              rw [← Bool.not_eq_true, on_iff, on, hm]; simp
            rw [this]; simp
          · rw [ite_eq_left rfl, map_smul, ann_mn, hp', annv, hb]
            cases hm' : m.testBit q'
            · have : Row.on ⟨2 ^ i ||| (2 ^ q ||| 2 ^ q'), 2 ^ q ||| 2 ^ q', ps, ps', q⟩ m = false := by
                rw [← Bool.not_eq_true, on_iff, on, hm']; simp
              rw [this]; simp
            · have : Row.on ⟨2 ^ i ||| (2 ^ q ||| 2 ^ q'), 2 ^ q ||| 2 ^ q', ps, ps', q⟩ m = true := by
                rw [on_iff, on]; exact ⟨hi, hm, hm'⟩
              rw [this]
              have ht : (m ^^^ (2 ^ i ||| (2 ^ q ||| 2 ^ q'))).testBit i = true := by simp [Nat.testBit_two_pow, hi]
              rw [mn_t ht, ite_eq_left rfl, map_smul, map_smul, smul_smul]
              refine Eq.trans ?_ (ite_eq_left rfl).symm
              rw [Row.sg, sc_xor, mn_congr L (m := m ^^^ 2 ^ q ^^^ 2 ^ q') (m' := m ^^^ (2 ^ i ||| (2 ^ q ||| 2 ^ q'))) fun j hj => by
                have h3 : i ≠ j := by omega
                by_cases h4 : q = j <;> by_cases h5 : q' = j <;> simp [h3, h4, h5]
                exact hne (h4.trans h5.symm)]
        · obtain rfl := Nat.eq_of_beq_eq_true hqq
          rw [Bool.cond_true, List.map_nil, List.sum_nil]
          split_ifs with hm
          · rw [map_smul, ann_mn, hp', annv, bit_flip, hm]; simp
          · simp

theorem newRow_off (l : Lt) (L : List Lt) {i m : ℕ} (r : Row) (hr : r ∈ newRow L i l) (hi : m.testBit i = true) :
    r.on m = false := by
  cases l with
  | V p => simp [newRow] at hr
  | C w =>
    rw [newRow] at hr
    cases hp : pos L (i + 1) w with
    | none => rw [hp] at hr; simp at hr
    | some x =>
      have := (pos_ge L (hp.trans rfl : pos L (i + 1) w = some (x.1, x.2))).1
      rw [hp] at hr; simp only [List.mem_singleton] at hr; subst hr
      have on := on_two (m := m) (i := i) (q := x.1) (q' := x.1) (by omega) (by omega)
      rw [Nat.or_self, hi] at on
      rw [← Bool.not_eq_true, on_iff, on]; simp
  | E a b =>
    rw [newRow] at hr
    cases hp : pos L (i + 1) b with
    | none => rw [hp] at hr; simp at hr
    | some x =>
      cases hp' : pos L (i + 1) a with
      | none => rw [hp, hp'] at hr; simp at hr
      | some x' =>
        have h1 := (pos_ge L (hp.trans rfl : pos L (i + 1) b = some (x.1, x.2))).1
        have h2 := (pos_ge L (hp'.trans rfl : pos L (i + 1) a = some (x'.1, x'.2))).1
        rw [hp, hp'] at hr
        change r ∈ (bif Nat.beq x.1 x'.1 then [] else _) at hr
        cases hq : Nat.beq x.1 x'.1
        · rw [hq, Bool.cond_false, List.mem_singleton] at hr; subst hr
          have on := on_two (m := m) (i := i) (q := x.1) (q' := x'.1) (by omega) (by omega)
          rw [hi] at on
          rw [← Bool.not_eq_true, on_iff, on]; simp
        · rw [hq] at hr; simp at hr

theorem tm_push (l : Lt) (L : List Lt) (i m : ℕ) (r : Row) (h : ∀ j ≤ i, r.t.testBit j = false) :
    tm K (l :: L) i m (r.push l i) = if m.testBit i then sc K l.odd • j1 l L (tm K L (i + 1) m r)
      else j0 l L (tm K L (i + 1) m r) := by
  have hb : (m ^^^ r.t).testBit i = m.testBit i := by rw [Nat.testBit_xor, h i le_rfl, Bool.xor_false]
  have hs : sc K ((r.push l i).sg m) = (if m.testBit i then sc K l.odd else 1) * sc K (r.sg m) := by
    rw [Row.sg, sc_xor, Row.sg, sc_xor, ← mul_assoc, ← sc_par_push]; rfl
  rw [tm, tm, hs]
  change (if r.on m then _ • mn K (l :: L) i (m ^^^ r.t) else 0) = _
  cases ho : r.on m
  · cases hi : m.testBit i
    · simp only [Bool.false_eq_true, ite_false, map_zero]
    · simp only [Bool.false_eq_true, ite_false, ite_true, map_zero, smul_zero]
  · cases hi : m.testBit i
    · rw [mn_f (hb.trans hi)]
      simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, map_smul]
    · rw [mn_t (hb.trans hi)]
      simp only [ite_true, map_smul, smul_smul]

theorem rows_ge : ∀ (L : List Lt) {i : ℕ}, ∀ r ∈ rows L i, ∀ j < i, r.t.testBit j = false
  | [], _, _, hr, _, _ => by simp [rows] at hr
  | l :: L, i, r, hr, j, hj => by
    rcases List.mem_append.1 hr with hr | hr
    · cases l with
      | V p => simp [newRow] at hr
      | C w =>
        rw [newRow] at hr
        cases hp : pos L (i + 1) w with
        | none => rw [hp] at hr; simp at hr
        | some x =>
          have := (pos_ge L (hp.trans rfl : pos L (i + 1) w = some (x.1, x.2))).1
          rw [hp] at hr; simp only [List.mem_singleton] at hr; subst hr
          simp [Nat.testBit_two_pow]; omega
      | E a b =>
        rw [newRow] at hr
        cases hp : pos L (i + 1) b with
        | none => rw [hp] at hr; simp at hr
        | some x =>
          cases hp' : pos L (i + 1) a with
          | none => rw [hp, hp'] at hr; simp at hr
          | some x' =>
            have h1 := (pos_ge L (hp.trans rfl : pos L (i + 1) b = some (x.1, x.2))).1
            have h2 := (pos_ge L (hp'.trans rfl : pos L (i + 1) a = some (x'.1, x'.2))).1
            rw [hp, hp'] at hr
            change r ∈ (bif Nat.beq x.1 x'.1 then [] else _) at hr
            cases hq : Nat.beq x.1 x'.1
            · rw [hq, Bool.cond_false, List.mem_singleton] at hr; subst hr
              simp [Nat.testBit_two_pow]; omega
            · rw [hq] at hr; simp at hr
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
      exact rows_ge L r' hr' j (by omega)

theorem map_sum' {A B : Type*} [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B] (f : A →ₗ[K] B) {ι : Type*}
    (g : ι → A) (l : List ι) : f (l.map g).sum = (l.map fun x => f (g x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- **The differential of a monomial.** -/
theorem d_mn : ∀ (L : List Lt) (i m : ℕ), (wd K L).d (mn K L i m) = ((rows L i).map (tm K L i m)).sum
  | [], _, _ => by change (0 : K) = _; simp [rows]; rfl
  | l :: L, i, m => by
    have ih := d_mn L (i + 1) m
    have hr : ∀ r ∈ rows L (i + 1), ∀ j ≤ i, r.t.testBit j = false := fun r hr j hj => rows_ge L r hr j (by omega)
    rw [rows, List.map_append, List.sum_append, List.map_map]
    cases hi : m.testBit i
    · have : (rows L (i + 1)).map (tm K (l :: L) i m ∘ Row.push l i) =
          (rows L (i + 1)).map fun r => j0 l L (tm K L (i + 1) m r) := by
        refine List.map_congr_left fun r h => ?_
        rw [Function.comp_apply, tm_push l L i m r (hr r h), hi]; rfl
      rw [mn_f hi, this]
      refine (d_j0 l L _).trans ?_
      rw [ih, map_sum', new_mn l L hi, add_comm]
    · have : (rows L (i + 1)).map (tm K (l :: L) i m ∘ Row.push l i) =
          (rows L (i + 1)).map fun r => (sc K l.odd • j1 l L) (tm K L (i + 1) m r) := by
        refine List.map_congr_left fun r h => ?_
        rw [Function.comp_apply, tm_push l L i m r (hr r h), hi]; rfl
      have h0 : ((newRow L i l).map (tm K (l :: L) i m)).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
        rw [tm, newRow_off l L r hr hi]; rfl
      rw [mn_t hi, this, h0, zero_add]
      refine (d_j1 l L _).trans ?_
      rw [ih, ← LinearMap.smul_apply, map_sum']

end Cx
end Granular
