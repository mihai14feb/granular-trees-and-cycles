import Granular.Words
import Granular.Concrete

/-!
# Certificates for the homology of a weight piece

`good` checks that a weight piece has homology in at most one degree, and `bad` that it has homology in a given degree. Weights
are coded in base 16: the digit number `p` is the weight at `p`.
-/

namespace Granular
universe u
variable {K : Type u} [Field K]

/-- The weight with the code `x`. -/
def wt (x : ℕ) : ℕ → ℤ := fun p => (dig x p : ℤ)

theorem dig_sub {x p : ℕ} (h : 1 ≤ dig x p) (j : ℕ) : (dig (x - 16 ^ p) j : ℤ) = dig x j - if j = p then 1 else 0 := by
  simp only [dig, Nat.shiftRight_eq_div_pow, show ∀ i : ℕ, 2 ^ (4 * i) = 16 ^ i from fun i => by rw [pow_mul]; norm_num] at *
  obtain ⟨a, r, hr, hx⟩ : ∃ a r, r < 16 ^ p ∧ x = a * 16 ^ p + r :=
    ⟨x / 16 ^ p, x % 16 ^ p, Nat.mod_lt _ (by positivity), by rw [mul_comm]; exact (Nat.div_add_mod _ _).symm⟩
  have ha : x / 16 ^ p = a := by
    rw [hx, Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ (by positivity), Nat.div_eq_of_lt hr, add_zero]
  rw [ha] at h
  have ha1 : 1 ≤ a := by by_contra hc; simp [show a = 0 by omega] at h
  have hx' : x - 16 ^ p = (a - 1) * 16 ^ p + r := by rw [hx, Nat.sub_mul, one_mul, Nat.sub_add_comm (Nat.le_mul_of_pos_left _ ha1)]
  have ha' : (x - 16 ^ p) / 16 ^ p = a - 1 := by
    rw [hx', Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ (by positivity), Nat.div_eq_of_lt hr, add_zero]
  rcases lt_trichotomy j p with hj | rfl | hj
  · obtain ⟨c, rfl⟩ : ∃ c, p = j + 1 + c := ⟨p - j - 1, by omega⟩
    have e : ∀ b, (b * 16 ^ (j + 1 + c) + r) / 16 ^ j % 16 = r / 16 ^ j % 16 := by
      intro b
      rw [show b * 16 ^ (j + 1 + c) + r = r + 16 ^ j * (16 * (b * 16 ^ c)) by ring, Nat.add_mul_div_left _ _ (by positivity),
        Nat.add_mul_mod_self_left]
    rw [hx', hx, e, e]; simp [hj.ne]
  · rw [ha, ha', ite_eq_left rfl]; omega
  · obtain ⟨c, rfl⟩ : ∃ c, j = p + 1 + c := ⟨j - p - 1, by omega⟩
    have e : ∀ y, y / 16 ^ (p + 1 + c) % 16 = y / 16 ^ p / 16 / 16 ^ c % 16 := fun y => by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; ring_nf
    rw [e, e, ha, ha', show (a - 1) / 16 = a / 16 by omega, ite_eq_right (by omega)]; simp

theorem wt_sub {x p : ℕ} (h : 1 ≤ dig x p) : wt (x - 16 ^ p) = wt x - Pi.single p 1 := by
  funext j
  rw [wt, dig_sub h, Pi.sub_apply, wt]
  by_cases hj : j = p
  · subst hj; simp
  · simp [hj]

theorem wt_zero : wt 0 = 0 := by funext j; simp [wt, dig]

/-- The letter can be removed from the weight `x`. -/
def Lt.has (x : ℕ) : Lt → Bool
  | .C w => Nat.ble 1 (dig x w)
  | .V p => Nat.ble 1 (dig x p)
  | .E a b => Nat.ble 1 (dig x a) && Nat.ble 1 (dig (x - 16 ^ a) b)

/-- The code of the weight after this. -/
def Lt.off (x : ℕ) : Lt → ℕ
  | .C w => x - 16 ^ w
  | .V p => x - 16 ^ p
  | .E a b => x - 16 ^ a - 16 ^ b

theorem Lt.wt_off {l : Lt} {x : ℕ} (h : l.has x = true) : wt (l.off x) = wt x - l.w := by
  cases l with
  | C w => exact wt_sub (Nat.le_of_ble_eq_true h)
  | V p => exact wt_sub (Nat.le_of_ble_eq_true h)
  | E a b =>
    simp only [Lt.has, Bool.and_eq_true] at h
    rw [Lt.off, wt_sub (Nat.le_of_ble_eq_true h.2), wt_sub (Nat.le_of_ble_eq_true h.1), Lt.w, sub_sub]

namespace Cx

theorem nonneg_wd (L : List Lt) : (wd K L).Nonneg := by
  induction L with
  | nil => exact nonneg_pt
  | cons l L ih =>
    intro v μ k z hz hv
    have h := (mem_wd l L).1 hz
    have h1 : 0 ≤ l.w v := by
      cases l with
      | C w => exact single_nonneg _ _
      | V p => exact single_nonneg _ _
      | E a b => exact add_nonneg (single_nonneg _ _) (single_nonneg _ _)
    rw [← j_split l L z, ih h.1 hv, ih (v := v) h.2 (by rw [Pi.sub_apply]; linarith), map_zero, map_zero, add_zero]

/-- How often the vertex occurs in the letter. -/
def _root_.Granular.Lt.cnt (v : ℕ) : Lt → ℕ
  | .C w => bif Nat.beq v w then 1 else 0
  | .V p => bif Nat.beq v p then 1 else 0
  | .E a b => (bif Nat.beq v a then 1 else 0) + bif Nat.beq v b then 1 else 0

/-- How often the vertex occurs in the word. -/
def cnt (v : ℕ) : List Lt → ℕ
  | [] => 0
  | l :: L => l.cnt v + cnt v L

theorem single_le (v p : ℕ) : (Pi.single p 1 : ℕ → ℤ) v ≤ ((bif Nat.beq v p then 1 else 0 : ℕ) : ℤ) := by
  by_cases h : v = p
  · subst h; rw [Nat.beq_refl]; simp
  · simp [h]

theorem w_le (l : Lt) (v : ℕ) : l.w v ≤ l.cnt v := by
  cases l with
  | C w => exact single_le _ _
  | V p => exact single_le _ _
  | E a b => rw [Lt.cnt, Nat.cast_add]; exact add_le_add (single_le _ _) (single_le _ _)

/-- Weights that are too large do not occur. -/
theorem wd_big : ∀ (L : List Lt) {v : ℕ} {μ : ℕ → ℤ} {k : ℤ} {z : (wd K L).M}, z ∈ (wd K L).W μ k → (cnt v L : ℤ) < μ v → z = 0
  | [], v, μ, k, z, hz, h => (free_pt v).W0 hz (by simp [cnt] at h; omega)
  | l :: L, v, μ, k, z, hz, h => by
    have h' := (mem_wd l L).1 hz
    have := w_le l v
    simp only [cnt, Nat.cast_add] at h
    have h0 : (0 : ℤ) ≤ l.cnt v := by positivity
    rw [← j_split l L z, wd_big L (v := v) h'.1 (by omega), wd_big L (v := v) h'.2 (by rw [Pi.sub_apply]; omega), map_zero, map_zero,
      add_zero]

/-- The weight at the vertices of the letter `l` is not too large for the word `L`. -/
def fits (L : List Lt) (x : ℕ) : Lt → Bool
  | .C w => Nat.ble (dig x w) (cnt w L)
  | .V p => Nat.ble (dig x p) (cnt p L)
  | .E a b => Nat.ble (dig x a) (cnt a L) && Nat.ble (dig x b) (cnt b L)

theorem of_not_fits {L : List Lt} {x : ℕ} {l : Lt} (h : fits L x l = false) {k : ℤ} {z : (wd K L).M} (hz : z ∈ (wd K L).W (wt x) k) :
    z = 0 := by
  have key : ∀ p, Nat.ble (dig x p) (cnt p L) = false → z = 0 := fun p hp => by
    refine wd_big L (v := p) hz ?_
    have : ¬ dig x p ≤ cnt p L := fun hle => by rw [Nat.ble_eq_true_of_le hle] at hp; exact Bool.noConfusion hp
    rw [wt]; omega
  cases l with
  | C w => exact key w h
  | V p => exact key p h
  | E a b =>
    rw [fits, Bool.and_eq_false_iff] at h
    exact h.elim (key a) (key b)

/-- The monomials of weight `x` with their degrees. The mask `m` and the degree `g` are added. -/
def bas : List Lt → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, x, m, g => bif Nat.beq x 0 then [(m, g)] else []
  | l :: L, i, x, m, g => (bif fits L x l then bas L (i + 1) x m g else []) ++
      bif l.has x && fits L (l.off x) l then bas L (i + 1) (l.off x) (m ||| 2 ^ i) (g + l.dg) else []

theorem bas_low : ∀ (L : List Lt) {i x m g : ℕ} {b : ℕ × ℕ}, b ∈ bas L i x m g → ∀ j < i, b.1.testBit j = m.testBit j
  | [], i, x, m, g, b, hb, j, _ => by
    rw [bas] at hb
    cases h : Nat.beq x 0 <;> rw [h] at hb <;> simp at hb
    rw [hb]
  | l :: L, i, x, m, g, b, hb, j, hj => by
    rcases List.mem_append.1 hb with hb | hb
    · cases h : fits L x l <;> rw [h] at hb
      · simp at hb
      · exact bas_low L hb j (by omega)
    · cases h : (l.has x && fits L (l.off x) l) <;> rw [h] at hb
      · simp at hb
      · rw [bas_low L hb j (by omega), Nat.testBit_or, Nat.testBit_two_pow]; simp; omega

theorem pt_deg {μ : ℕ → ℤ} {k : ℤ} {z : (pt : Cx K ℕ).M} (hz : z ∈ (pt : Cx K ℕ).W μ k) (hk : k ≠ 0) : z = 0 := by
  have h : ¬ (μ = 0 ∧ k = 0) := fun h => hk h.2
  simp only [pt] at hz; rw [ite_eq_right h] at hz; exact hz

/-- The letter does not occur in the weight `x`. -/
theorem of_not_has {L : List Lt} {x : ℕ} {l : Lt} (h : l.has x = false) {k : ℤ} {z : (wd K L).M}
    (hz : z ∈ (wd K L).W (wt x - l.w) k) : z = 0 := by
  have key : ∀ y p, Nat.ble 1 (dig y p) = false → wt y p = 0 := fun y p hp => by
    have : ¬ 1 ≤ dig y p := fun hle => by rw [Nat.ble_eq_true_of_le hle] at hp; exact Bool.noConfusion hp
    rw [wt]; omega
  cases l with
  | C w => exact nonneg_wd L (v := w) hz (by rw [Pi.sub_apply, key x w h, Lt.w]; simp)
  | V p => exact nonneg_wd L (v := p) hz (by rw [Pi.sub_apply, key x p h, Lt.w]; simp)
  | E a b =>
    rw [Lt.has, Bool.and_eq_false_iff] at h
    by_cases ha : Nat.ble 1 (dig x a) = false
    · refine nonneg_wd L (v := a) hz ?_
      have := single_nonneg b a
      rw [Pi.sub_apply, key x a ha, Lt.w, Pi.add_apply, Pi.single_eq_same]; linarith
    · have h2 := key _ b (h.resolve_left ha)
      rw [wt_sub (Nat.le_of_ble_eq_true (by simpa using ha))] at h2
      refine nonneg_wd L (v := b) hz ?_
      rw [Lt.w, ← sub_sub, Pi.sub_apply, h2, Pi.single_eq_same]; norm_num

/-- A homogeneous element lies in a subspace if all its monomials do. -/
theorem mem_of_bas : ∀ (L : List Lt) {i x m g : ℕ} {k : ℤ} {z : (wd K L).M} (S : Submodule K (wd K L).M),
    (∀ j, i ≤ j → m.testBit j = false) → z ∈ (wd K L).W (wt x) k →
    (∀ b ∈ bas L i x m g, (b.2 : ℤ) = g + k → mn K L i b.1 ∈ S ∨ cf K L i b.1 z = 0) → z ∈ S
  | [], i, x, m, g, k, z, S, _, hz, h => by
    by_cases hz0 : z = 0
    · rw [hz0]; exact S.zero_mem
    have hx : wt x = 0 := by
      by_contra hc
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hc
      exact hz0 ((free_pt p).W0 hz hp)
    have hk : k = 0 := by
      by_contra hc; exact hz0 (pt_deg hz hc)
    have hx0 : x = 0 := by
      have h1 : ∀ p, dig x p = 0 := fun p => by have := congrFun hx p; rw [wt, Pi.zero_apply] at this; exact_mod_cast this
      refine Nat.eq_of_testBit_eq fun j => ?_
      have h2 := h1 (j / 4)
      have h3 : (dig x (j / 4)).testBit (j % 4) = x.testBit j := by
        rw [dig, show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
        have : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
        simp [this, Nat.div_add_mod]
      rw [← h3, h2, Nat.zero_testBit, Nat.zero_testBit]
    have := h (m, g) (by rw [bas, hx0]; exact List.mem_singleton.2 rfl) (by simp [hk])
    rcases this with h1 | h1
    · have : ∀ c : K, c • mn K [] i m = c := fun c => mul_one c
      exact this z ▸ S.smul_mem (z : K) h1
    · exact (hz0 h1).elim
  | l :: L, i, x, m, g, k, z, S, hm, hz, h => by
    have h' := (mem_wd l L).1 hz
    rw [← j_split l L z]
    refine S.add_mem ?_ ?_
    · cases hf : fits L x l
      · rw [of_not_fits hf h'.1, map_zero]; exact S.zero_mem
      refine mem_of_bas L (i := i + 1) (m := m) (g := g) (S.comap (j0 l L)) (fun j hj => hm j (by omega)) h'.1 fun b hb hbk => ?_
      have hbi : b.1.testBit i = false := (bas_low L hb i (by omega)).trans (hm i le_rfl)
      have := h b (List.mem_append_left _ (by rw [hf]; exact hb)) hbk
      rwa [mn_f hbi, cf_f hbi] at this
    · cases hf : (l.has x && fits L (l.off x) l)
      · cases hh : l.has x
        · have : q1 l L z = 0 := of_not_has hh h'.2
          rw [this, map_zero]; exact S.zero_mem
        · rw [hh, Bool.true_and] at hf
          rw [of_not_fits (z := q1 l L z) hf (by rw [Lt.wt_off hh]; exact h'.2), map_zero]; exact S.zero_mem
      have hh : l.has x = true := (Bool.and_eq_true_iff.1 hf).1
      refine mem_of_bas L (i := i + 1) (m := m ||| 2 ^ i) (g := g + l.dg) (S.comap (j1 l L)) (fun j hj => ?_)
        (by rw [Lt.wt_off hh]; exact h'.2) fun b hb hbk => ?_
      · rw [Nat.testBit_or, hm j (by omega), Nat.testBit_two_pow]; simp; omega
      · have hbi : b.1.testBit i = true := by rw [bas_low L hb i (by omega), Nat.testBit_or, Nat.testBit_two_pow]; simp
        have := h b (List.mem_append_right _ (by rw [hf]; exact hb)) (by rw [hbk]; push_cast; ring)
        rwa [mn_t hbi, cf_t hbi] at this

/-- The degree of a monomial. -/
def dgm : List Lt → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | l :: L, i, m => (bif m.testBit i then l.dg else 0) + dgm L (i + 1) m

/-- The monomial has the weight `x`. -/
def inW : List Lt → ℕ → ℕ → ℕ → Bool
  | [], _, x, _ => Nat.beq x 0
  | l :: L, i, x, m => bif m.testBit i then l.has x && inW L (i + 1) (l.off x) m else inW L (i + 1) x m

theorem mn_mem : ∀ (L : List Lt) {i x m : ℕ}, inW L i x m = true → mn K L i m ∈ (wd K L).W (wt x) (dgm L i m)
  | [], i, x, m, h => by
    obtain rfl := Nat.eq_of_beq_eq_true h
    rw [wt_zero]
    change mn K [] i m ∈ (pt : Cx K ℕ).W 0 (0 : ℕ)
    simp only [pt]; rw [ite_eq_left (by simp)]; exact (Submodule.mem_top : (1 : K) ∈ (⊤ : Submodule K K))
  | l :: L, i, x, m, h => by
    rw [inW] at h
    rw [dgm]
    cases hi : m.testBit i
    · rw [hi, Bool.cond_false] at h
      rw [mn_f hi, mem_wd, q0_j0, q1_j0, Bool.cond_false, zero_add]
      exact ⟨mn_mem L h, Submodule.zero_mem _⟩
    · rw [hi, Bool.cond_true, Bool.and_eq_true] at h
      rw [mn_t hi, mem_wd, q0_j1, q1_j1, Bool.cond_true]
      refine ⟨Submodule.zero_mem _, ?_⟩
      have := mn_mem L h.2
      rw [Lt.wt_off h.1] at this
      exact mem_congr this rfl (by push_cast; ring)

/-- The coefficients of a homogeneous element at monomials of another degree are zero. -/
theorem cf_deg : ∀ (L : List Lt) {i m : ℕ} {μ : ℕ → ℤ} {k : ℤ} {z : (wd K L).M}, z ∈ (wd K L).W μ k → (dgm L i m : ℤ) ≠ k →
    cf K L i m z = 0
  | [], i, m, μ, k, z, hz, h => by rw [show z = 0 from pt_deg hz (fun e => h (by rw [e]; rfl)), map_zero]
  | l :: L, i, m, μ, k, z, hz, h => by
    have h' := (mem_wd l L).1 hz
    rw [dgm] at h
    cases hi : m.testBit i
    · rw [hi, Bool.cond_false, zero_add] at h; rw [cf_f hi]; exact cf_deg L h'.1 h
    · rw [hi, Bool.cond_true] at h; rw [cf_t hi]; exact cf_deg L h'.2 (fun e => h (by push_cast; linarith))

theorem bas_mem : ∀ (L : List Lt) {i x m g : ℕ} {b : ℕ × ℕ}, (∀ j, i ≤ j → m.testBit j = false) → b ∈ bas L i x m g →
    inW L i x b.1 = true ∧ b.2 = g + dgm L i b.1
  | [], i, x, m, g, b, _, hb => by
    rw [bas] at hb
    cases h : Nat.beq x 0 <;> rw [h] at hb <;> simp at hb
    rw [hb]; exact ⟨h, rfl⟩
  | l :: L, i, x, m, g, b, hm, hb => by
    rcases List.mem_append.1 hb with hb | hb
    · cases h : fits L x l <;> rw [h] at hb
      · simp at hb
      · have hbi : b.1.testBit i = false := (bas_low L hb i (by omega)).trans (hm i le_rfl)
        have := bas_mem L (fun j hj => hm j (by omega)) hb
        rw [inW, dgm, hbi, Bool.cond_false, Bool.cond_false, zero_add]; exact this
    · cases h : (l.has x && fits L (l.off x) l) <;> rw [h] at hb
      · simp at hb
      · have hbi : b.1.testBit i = true := by rw [bas_low L hb i (by omega), Nat.testBit_or, Nat.testBit_two_pow]; simp
        have := bas_mem L (fun j hj => by rw [Nat.testBit_or, hm j (by omega), Nat.testBit_two_pow]; simp; omega) hb
        rw [inW, dgm, hbi, Bool.cond_true, Bool.cond_true, (Bool.and_eq_true_iff.1 h).1, Bool.true_and, this.2]
        exact ⟨this.1, by ring⟩

theorem bas_lt : ∀ (L : List Lt) {i x m g : ℕ} {b : ℕ × ℕ}, m < 2 ^ i → b ∈ bas L i x m g → b.1 < 2 ^ (i + L.length)
  | [], i, x, m, g, b, hm, hb => by
    rw [bas] at hb
    cases h : Nat.beq x 0 <;> rw [h] at hb <;> simp at hb
    rw [hb]; exact hm
  | l :: L, i, x, m, g, b, hm, hb => by
    have h2 : 2 ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [List.length_cons, show i + (L.length + 1) = i + 1 + L.length by ring]
    rcases List.mem_append.1 hb with hb | hb
    · cases h : fits L x l <;> rw [h] at hb
      · simp at hb
      · exact bas_lt L (by omega) hb
    · cases h : (l.has x && fits L (l.off x) l) <;> rw [h] at hb
      · simp at hb
      · exact bas_lt L (Nat.or_lt_two_pow (by omega) h2) hb

/-! ### Linear combinations of monomials -/

/-- The combination with the coefficients and masks in the list. -/
noncomputable def ev (K : Type u) [Field K] (L : List Lt) (Y : List (ℤ × ℕ)) : (wd K L).M :=
  (Y.map fun p => (p.1 : K) • mn K L 0 p.2).sum

/-- The coefficient at `a` of the differential of a combination. -/
def cfd (R : List Row) (Y : List (ℤ × ℕ)) (a : ℕ) : ℤ :=
  (Y.map fun p => p.1 * (R.map fun r => bif r.on p.2 && Nat.beq (p.2 ^^^ r.t) a then (bif r.sg p.2 then -1 else 1) else 0).sum).sum

/-- The monomials that occur in the differential of a combination. -/
def tg (R : List Row) (Y : List (ℤ × ℕ)) : List ℕ := Y.flatMap fun p => (R.filter (·.on p.2)).map (p.2 ^^^ ·.t)

theorem cfd_out {R : List Row} {Y : List (ℤ × ℕ)} {a : ℕ} (h : a ∉ tg R Y) : cfd R Y a = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  rw [List.sum_eq_zero, mul_zero]
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  cases h1 : r.on p.2
  · rfl
  cases h2 : Nat.beq (p.2 ^^^ r.t) a
  · rfl
  refine (h (List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, h1⟩, Nat.eq_of_beq_eq_true h2⟩⟩)).elim

theorem cf_d {L : List Lt} (hR : ∀ r ∈ rows L 0, r.t < 2 ^ L.length) {Y : List (ℤ × ℕ)} (hY : ∀ p ∈ Y, p.2 < 2 ^ L.length)
    {a : ℕ} (ha : a < 2 ^ L.length) : cf K L 0 a ((wd K L).d (ev K L Y)) = (cfd (rows L 0) Y a : K) := by
  have key : ∀ p ∈ Y, cf K L 0 a ((wd K L).d (mn K L 0 p.2)) = (((rows L 0).map fun r =>
      bif r.on p.2 && Nat.beq (p.2 ^^^ r.t) a then (bif r.sg p.2 then -1 else 1) else 0).sum : ℤ) := by
    intro p hp
    rw [d_mn, map_sum', Int.cast_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun r hr => ?_)
    rw [tm, Function.comp_apply]
    cases h1 : r.on p.2
    · simp
    · rw [ite_eq_left rfl, map_smul, cf_mn ha (Nat.xor_lt_two_pow (hY p hp) (hR r hr))]
      cases h2 : Nat.beq (p.2 ^^^ r.t) a
      · rw [ite_eq_right fun e => by rw [e, Nat.beq_refl] at h2; exact Bool.noConfusion h2]; simp
      · rw [ite_eq_left (Nat.eq_of_beq_eq_true h2)]; cases r.sg p.2 <;> simp [sc]
  rw [ev, map_sum', map_sum', cfd, Int.cast_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun p hp => ?_)
  rw [map_smul, map_smul, key p hp, smul_eq_mul, Function.comp_apply, Int.cast_mul]

theorem ev_mem {L : List Lt} {Y : List (ℤ × ℕ)} {S : Submodule K (wd K L).M} (h : ∀ p ∈ Y, mn K L 0 p.2 ∈ S) : ev K L Y ∈ S := by
  rw [ev]
  induction Y with
  | nil => simp
  | cons p Y ih =>
    rw [List.map_cons, List.sum_cons]
    exact S.add_mem (S.smul_mem _ (h p (by simp))) (ih fun q hq => h q (by simp [hq]))

/-- A linear map that vanishes on all monomials of a weight piece vanishes on the piece. -/
theorem zero_of_bas {L : List Lt} {x : ℕ} {k : ℤ} {N : Type*} [AddCommGroup N] [Module K N] (F : (wd K L).M →ₗ[K] N)
    (h : ∀ b ∈ bas L 0 x 0 0, (b.2 : ℤ) = k → F (mn K L 0 b.1) = 0) {z : (wd K L).M} (hz : z ∈ (wd K L).W (wt x) k) : F z = 0 :=
  LinearMap.mem_ker.1 (mem_of_bas L (LinearMap.ker F) (fun j _ => Nat.zero_testBit j) hz fun b hb hbk =>
    Or.inl (LinearMap.mem_ker.2 (h b hb (by simpa using hbk))))

/-! ### Homology in a given degree -/

/-- The coefficient at `m`. -/
def look (φ : List (ℤ × ℕ)) (m : ℕ) : ℤ := (φ.map fun p => bif Nat.beq p.2 m then p.1 else 0).sum

/-- The value of the functional `φ` on the differential of a monomial. -/
def prd (R : List Row) (φ : List (ℤ × ℕ)) (m : ℕ) : ℤ :=
  (R.map fun r => bif r.on m then (bif r.sg m then -1 else 1) * look φ (m ^^^ r.t) else 0).sum

/-- `z` is a cycle of weight `x` and degree `k`, `φ` vanishes on all boundaries and not on `z`. -/
def bad (L : List Lt) (R : List Row) (x k : ℕ) (z φ : List (ℤ × ℕ)) : Bool :=
  (R.all fun r => Nat.blt r.t (2 ^ L.length)) &&
  (z.all fun p => Nat.blt p.2 (2 ^ L.length) && inW L 0 x p.2 && Nat.beq (dgm L 0 p.2) k) &&
  (φ.all fun p => Nat.blt p.2 (2 ^ L.length)) &&
  ((tg R z).all fun a => Nat.blt a (2 ^ L.length) && cfd R z a == 0) &&
  ((bas L 0 x 0 0).all fun b => !Nat.beq b.2 (k + 1) || prd R φ b.1 == 0) &&
  !((z.map fun p => p.1 * look φ p.2).sum == 0)

theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]

theorem bad_sound [CharZero K] {L : List Lt} {R : List Row} (hR : rows L 0 = R) {x k : ℕ} {z φ : List (ℤ × ℕ)}
    (h : bad L R x k z φ = true) : ¬ (wd K L).Exact (wt x) k := by
  subst hR
  simp only [bad, Bool.and_eq_true, List.all_eq_true, blt_iff, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  set F : (wd K L).M →ₗ[K] K := (φ.map fun p => (p.1 : K) • cf K L 0 p.2).sum with hF
  have hF1 : ∀ v, F v = (φ.map fun p => (p.1 : K) * cf K L 0 p.2 v).sum := by
    intro v
    rw [hF]
    clear h3 h5 h6 hF
    induction φ with
    | nil => simp
    | cons p φ ih => simp [ih]
  have hF2 : ∀ m < 2 ^ L.length, F (mn K L 0 m) = (look φ m : K) := by
    intro m hm
    rw [hF1, look, Int.cast_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun p hp => ?_)
    rw [cf_mn (h3 p hp) hm, Function.comp_apply]
    cases e : Nat.beq p.2 m
    · rw [ite_eq_right fun e' => by rw [e', Nat.beq_refl] at e; exact Bool.noConfusion e]; simp
    · rw [ite_eq_left (Nat.eq_of_beq_eq_true e).symm]; simp
  have hz : ev K L z ∈ (wd K L).W (wt x) k := by
    refine ev_mem fun p hp => ?_
    have := (h2 p hp)
    exact mem_congr (mn_mem L this.1.2) rfl (by rw [Nat.eq_of_beq_eq_true this.2])
  have dz : (wd K L).d (ev K L z) = 0 := by
    have h0 := (wd K L).dW hz
    have hall : ∀ b ∈ bas L 0 x 0 0, cf K L 0 b.1 ((wd K L).d (ev K L z)) = 0 := by
      intro b hb
      have hb2 : b.1 < 2 ^ L.length := by simpa using bas_lt L (i := 0) (by norm_num) hb
      rw [cf_d h1 (fun p hp => (h2 p hp).1.1) hb2]
      by_cases hb1 : b.1 ∈ tg (rows L 0) z
      · rw [(h4 b.1 hb1).2, Int.cast_zero]
      · rw [cfd_out hb1, Int.cast_zero]
    exact (Submodule.mem_bot K).1 (mem_of_bas L (i := 0) (m := 0) (g := 0) (⊥ : Submodule K (wd K L).M)
      (fun j _ => Nat.zero_testBit j) h0 fun b hb _ => Or.inr (hall b hb))
  intro H
  obtain ⟨y, hy, e⟩ := H _ hz dz
  have h0 : F ((wd K L).d y) = 0 := by
    refine zero_of_bas (F ∘ₗ (wd K L).d) (fun b hb hbk => ?_) hy
    have hbk' : b.2 = k + 1 := by exact_mod_cast hbk
    have hb1 : b.1 < 2 ^ L.length := by simpa using bas_lt L (i := 0) (by norm_num) hb
    have hb2 := (h5 b hb).resolve_left (by rw [hbk', Nat.beq_refl]; exact fun h => Bool.noConfusion h)
    rw [LinearMap.comp_apply, d_mn, map_sum', ← Int.cast_zero, ← hb2, prd, Int.cast_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun r hr => ?_)
    rw [tm, Function.comp_apply]
    cases h1' : r.on b.1
    · simp
    · rw [ite_eq_left rfl, map_smul, hF2 _ (Nat.xor_lt_two_pow hb1 (h1 r hr))]; cases r.sg b.1 <;> simp [sc]
  apply h6
  have : F (ev K L z) = (((z.map fun p => p.1 * look φ p.2).sum : ℤ) : K) := by
    rw [ev, map_sum', Int.cast_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun p hp => ?_)
    rw [map_smul, hF2 _ (h2 p hp).1.1, Function.comp_apply, Int.cast_mul, smul_eq_mul]
  rw [← e, h0] at this
  exact_mod_cast this.symm

/-! ### Homology in at most one degree -/

/-- A step of a triangular certificate: a monomial `a` and the combination `u y + r`. -/
structure Step where
  a : ℕ
  u : ℤ
  y : ℕ
  r : List (ℤ × ℕ)

def Step.Y (s : Step) : List (ℤ × ℕ) := (s.u, s.y) :: s.r

/-- The terms of the differential of a combination. -/
def dl (R : List Row) (Y : List (ℤ × ℕ)) : List (ℤ × ℕ) :=
  Y.flatMap fun p => (R.filter (·.on p.2)).map fun r => (bif r.sg p.2 then -p.1 else p.1, p.2 ^^^ r.t)

/-- The coefficient at `a` of a list of terms. -/
def co (D : List (ℤ × ℕ)) (a : ℕ) : ℤ := ((D.filter fun p => Nat.beq p.2 a).map (·.1)).sum

theorem co_dl (R : List Row) (a : ℕ) : ∀ Y : List (ℤ × ℕ), co (dl R Y) a = cfd R Y a
  | [] => rfl
  | p :: Y => by
    have h1 : cfd R (p :: Y) a = p.1 * (R.map fun r => bif r.on p.2 && Nat.beq (p.2 ^^^ r.t) a then (bif r.sg p.2 then -1 else 1)
      else 0).sum + cfd R Y a := by simp [cfd]
    have h2 : co (dl R (p :: Y)) a = co ((R.filter (·.on p.2)).map fun r => (bif r.sg p.2 then -p.1 else p.1, p.2 ^^^ r.t)) a +
      co (dl R Y) a := by simp [co, dl]
    rw [h1, h2, co_dl R a Y]
    congr 1
    clear h1 h2
    induction R with
    | nil => simp [co]
    | cons r R ih =>
      rw [List.map_cons, List.sum_cons, mul_add, ← ih]
      cases h : r.on p.2
      · simp [h]
      · cases h' : Nat.beq (p.2 ^^^ r.t) a <;> cases hs : r.sg p.2 <;> simp [h, h', hs, co]

theorem mem_dl {R : List Row} {Y : List (ℤ × ℕ)} {a : ℕ} (h : a ∈ tg R Y) : ∃ p ∈ dl R Y, p.2 = a := by
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
  exact ⟨_, List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨r, hr, rfl⟩⟩, rfl⟩

/-- The monomial belongs to the word and has the weight `x`. -/
def mem (L : List Lt) (x y : ℕ) : Bool := Nat.blt y (2 ^ L.length) && inW L 0 x y

/-- The differential of `s.Y` contains `s.a`, and no monomial of the set `A`. The remainder of `s.Y` lies in the set `U`. All
monomials of `s.Y` have the weight `x` and the same degree. The sets are coded by their bits. -/
def Step.ok (L : List Lt) (R : List Row) (x A U : ℕ) (s : Step) : Bool :=
  Nat.blt s.a (2 ^ L.length) && mem L x s.y && !(s.u == 0) && !(co (dl R s.Y) s.a == 0) &&
  ((dl R s.Y).all fun p => !A.testBit p.2 || co (dl R s.Y) p.2 == 0) &&
  s.r.all fun p => U.testBit p.2 && mem L x p.2 && Nat.beq (dgm L 0 p.2) (dgm L 0 s.y)

/-- The value `f n`. The kernel evaluates `n` before it unfolds `f`. -/
def force {β : Type*} (n : ℕ) (f : ℕ → β) : β :=
  match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem force_eq {β : Type*} (n : ℕ) (f : ℕ → β) : force n f = f n := by cases n <;> rfl

/-- The checker for the steps. In the end every monomial of a degree different from `κ` has been used. -/
def chk (L : List Lt) (R : List Row) (bs : List (ℕ × ℕ)) (x κ : ℕ) : List Step → ℕ → ℕ → Bool
  | [], A, U => bs.all fun b => Nat.beq b.2 κ || (A.testBit b.1 || U.testBit b.1)
  | s :: ss, A, U => s.ok L R x A U && force (A ||| 2 ^ s.a) fun A => force (U ||| 2 ^ s.y) fun U => chk L R bs x κ ss A U

/-- How often the vertices of the letter `l` occur in the word `L`. -/
def cn (L : List Lt) : Lt → ℕ × ℕ
  | .C w => (cnt w L, 0)
  | .V p => (cnt p L, 0)
  | .E a b => (cnt a L, cnt b L)

/-- The letters with the numbers of later occurrences of their vertices. -/
def ct : List Lt → List (Lt × ℕ × ℕ)
  | [] => []
  | l :: L => (l, cn L l) :: ct L

def fits' (c : ℕ × ℕ) (x : ℕ) : Lt → Bool
  | .C w => Nat.ble (dig x w) c.1
  | .V p => Nat.ble (dig x p) c.1
  | .E a b => Nat.ble (dig x a) c.1 && Nat.ble (dig x b) c.2

/-- The function `bas` with a table of the occurrences. -/
def bas' : List (Lt × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, x, m, g => bif Nat.beq x 0 then [(m, g)] else []
  | q :: T, i, x, m, g => (bif fits' q.2 x q.1 then bas' T (i + 1) x m g else []) ++
      bif q.1.has x then force (q.1.off x) fun y => bif fits' q.2 y q.1 then bas' T (i + 1) y (m ||| 2 ^ i) (g + q.1.dg) else [] else []

theorem bas'_ct : ∀ (L : List Lt) (i x m g : ℕ), bas' (ct L) i x m g = bas L i x m g
  | [], _, _, _, _ => rfl
  | l :: L, i, x, m, g => by
    have e : ∀ y, fits' (cn L l) y l = fits L y l := fun y => by cases l <;> rfl
    rw [ct, bas', bas, force_eq, e, e, bas'_ct L, bas'_ct L]
    cases l.has x <;> simp

def good (L : List Lt) (T : List (Lt × ℕ × ℕ)) (R : List Row) (x κ : ℕ) (ss : List Step) : Bool :=
  chk L R (bas' T 0 x 0 0) x κ ss 0 0

section good
variable [CharZero K] {L : List Lt} {x : ℕ}

omit [CharZero K] in
theorem mem_B {y : ℕ} (h : mem L x y = true) : y < 2 ^ L.length ∧ mn K L 0 y ∈ (wd K L).W (wt x) (dgm L 0 y) := by
  rw [mem, Bool.and_eq_true, blt_iff] at h
  exact ⟨h.1, mn_mem L h.2⟩

/-- What `Step.ok` means. -/
structure Step.Ok (K : Type u) [Field K] (L : List Lt) (x A U : ℕ) (s : Step) : Prop where
  ha : s.a < 2 ^ L.length
  hu : (s.u : K) ≠ 0
  hs : cf K L 0 s.a ((wd K L).d (ev K L s.Y)) ≠ 0
  hA : ∀ a < 2 ^ L.length, A.testBit a = true → cf K L 0 a ((wd K L).d (ev K L s.Y)) = 0
  hr : ∀ p ∈ s.r, U.testBit p.2 = true
  hW : ev K L s.Y ∈ (wd K L).W (wt x) (dgm L 0 s.y)

theorem Step.ok_spec (hR : ∀ r ∈ rows L 0, r.t < 2 ^ L.length) {A U : ℕ} {s : Step}
    (h : s.ok L (rows L 0) x A U = true) : s.Ok K L x A U := by
  simp only [Step.ok, Bool.and_eq_true, List.all_eq_true, blt_iff, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  rw [co_dl] at h4
  have hY : ∀ p ∈ s.Y, p.2 < 2 ^ L.length := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact (mem_B (K := K) h2).1
    · exact (mem_B (K := K) (h6 p hp).1.2).1
  refine ⟨h1, by exact_mod_cast h3, ?_, fun a ha haA => ?_, fun p hp => (h6 p hp).1.1, ev_mem fun p hp => ?_⟩
  · rw [cf_d hR hY h1]; exact_mod_cast h4
  · rw [cf_d hR hY ha]
    by_cases hat : a ∈ tg (rows L 0) s.Y
    · obtain ⟨p, hp, rfl⟩ := mem_dl hat
      rw [← co_dl, (h5 p hp).resolve_left (by rw [haA]; exact fun h => Bool.noConfusion h), Int.cast_zero]
    · rw [cfd_out hat, Int.cast_zero]
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact (mem_B h2).2
    · have := (mem_B (K := K) (h6 p hp).1.2).2
      rwa [Nat.eq_of_beq_eq_true (h6 p hp).2] at this

theorem bit_or {A a j : ℕ} : (A ||| 2 ^ a).testBit j = true ↔ A.testBit j = true ∨ a = j := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]

variable {κ : ℕ} (hR : ∀ r ∈ rows L 0, r.t < 2 ^ L.length)
include hR

/-- The leading monomials lie in every subspace that contains the combinations. -/
theorem chk_lead (S : Submodule K (wd K L).M) : ∀ (ss : List Step) (A U : ℕ),
    chk L (rows L 0) (bas L 0 x 0 0) x κ ss A U = true → (∀ y, U.testBit y = true → mn K L 0 y ∈ S) →
    (∀ s ∈ ss, ev K L s.Y ∈ S) → ∀ s ∈ ss, mn K L 0 s.y ∈ S
  | [], _, _, _, _, _ => by simp
  | s :: ss, A, U, h, hU, hS => by
    rw [chk, force_eq, force_eq, Bool.and_eq_true] at h
    have ok := Step.ok_spec (K := K) hR h.1
    have h0 : mn K L 0 s.y ∈ S := by
      have h1 := hS s (by simp)
      have h2 : ev K L s.r ∈ S := ev_mem fun p hp => hU _ (ok.hr p hp)
      have h3 : ev K L s.Y = (s.u : K) • mn K L 0 s.y + ev K L s.r := by simp [ev, Step.Y]
      have h4 : (s.u : K) • mn K L 0 s.y ∈ S := by
        have := S.sub_mem h1 h2; rwa [h3, add_sub_cancel_right] at this
      have := S.smul_mem (s.u : K)⁻¹ h4
      rwa [smul_smul, inv_mul_cancel₀ ok.hu, one_smul] at this
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h0
    · exact chk_lead S ss _ _ h.2 (fun y hy => (bit_or.1 hy).elim (hU y) fun e => e ▸ h0) (fun t ht => hS t (by simp [ht])) t ht

/-- The differential is injective on the span of the combinations. -/
theorem chk_inj : ∀ (ss : List Step) (A U : ℕ), chk L (rows L 0) (bas L 0 x 0 0) x κ ss A U = true →
    ∀ z ∈ Submodule.span K {v | ∃ s ∈ ss, v = ev K L s.Y},
      (∀ a < 2 ^ L.length, A.testBit a = true → cf K L 0 a ((wd K L).d z) = 0) ∧ ((wd K L).d z = 0 → z = 0)
  | [], A, U, _, z, hz => by
    have : z = 0 := by simpa using hz
    subst this; simp
  | s :: ss, A, U, h, z, hz => by
    rw [chk, force_eq, force_eq, Bool.and_eq_true] at h
    have ok := Step.ok_spec (K := K) hR h.1
    have e : {v | ∃ t ∈ s :: ss, v = ev K L t.Y} = insert (ev K L s.Y) {v | ∃ t ∈ ss, v = ev K L t.Y} := by
      ext v; simp
    rw [e, Submodule.mem_span_insert] at hz
    obtain ⟨c, z', hz', rfl⟩ := hz
    have ih := chk_inj ss _ _ h.2 z' hz'
    refine ⟨fun a ha haA => ?_, fun hd => ?_⟩
    · rw [map_add, map_smul, map_add, map_smul, ok.hA a ha haA, ih.1 a ha (bit_or.2 (Or.inl haA)), smul_zero, add_zero]
    · have h1 : cf K L 0 s.a ((wd K L).d (c • ev K L s.Y + z')) = 0 := by rw [hd, map_zero]
      rw [map_add, map_smul, map_add, map_smul, ih.1 s.a ok.ha (bit_or.2 (Or.inr rfl)), add_zero, smul_eq_mul] at h1
      have hc : c = 0 := (mul_eq_zero.1 h1).resolve_right ok.hs
      rw [hc, zero_smul, zero_add] at hd ⊢
      exact ih.2 hd

/-- Every element is a boundary plus an element of any subspace that contains the leading monomials. -/
theorem chk_red (S : Submodule K (wd K L).M) {k : ℤ} (hk : k ≠ κ) : ∀ (ss : List Step) (A U : ℕ),
    chk L (rows L 0) (bas L 0 x 0 0) x κ ss A U = true → (∀ y, U.testBit y = true → mn K L 0 y ∈ S) →
    (∀ s ∈ ss, mn K L 0 s.y ∈ S) → (∀ a, A.testBit a = true → a < 2 ^ L.length) → ∀ z ∈ (wd K L).W (wt x) k,
    (∀ a, A.testBit a = true → cf K L 0 a z = 0) → ∃ y ∈ (wd K L).W (wt x) (k + 1), z - (wd K L).d y ∈ S
  | [], A, U, h, hU, _, _, z, hz, hA => by
    rw [chk, List.all_eq_true] at h
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero, sub_zero]
    refine mem_of_bas L (i := 0) (m := 0) (g := 0) S (fun j _ => Nat.zero_testBit j) hz fun b hb hbk => ?_
    have := h b hb
    rw [Bool.or_eq_true, Bool.or_eq_true] at this
    rcases this with h1 | h1 | h1
    · refine (hk ?_).elim
      rw [← Nat.eq_of_beq_eq_true h1, hbk]; simp
    · exact Or.inr (hA _ h1)
    · exact Or.inl (hU _ h1)
  | s :: ss, A, U, h, hU, hS, hlt, z, hz, hA => by
    rw [chk, force_eq, force_eq, Bool.and_eq_true] at h
    have ok := Step.ok_spec (K := K) hR h.1
    have hU' : ∀ y, (U ||| 2 ^ s.y).testBit y = true → mn K L 0 y ∈ S := fun y hy =>
      (bit_or.1 hy).elim (hU y) fun e => e ▸ hS s (by simp)
    have hlt' : ∀ a, (A ||| 2 ^ s.a).testBit a = true → a < 2 ^ L.length := fun a ha =>
      (bit_or.1 ha).elim (hlt a) fun e => e ▸ ok.ha
    by_cases h0 : cf K L 0 s.a z = 0
    · exact chk_red S hk ss _ _ h.2 hU' (fun t ht => hS t (by simp [ht])) hlt' z hz fun a ha =>
        (bit_or.1 ha).elim (hA a) fun e => e ▸ h0
    · have e1 : (dgm L 0 s.a : ℤ) = k := by by_contra hc; exact h0 (cf_deg L hz hc)
      have e2 : (dgm L 0 s.a : ℤ) = dgm L 0 s.y - 1 := by by_contra hc; exact ok.hs (cf_deg L ((wd K L).dW ok.hW) hc)
      set t := cf K L 0 s.a z / cf K L 0 s.a ((wd K L).d (ev K L s.Y)) with ht
      have hW : t • ev K L s.Y ∈ (wd K L).W (wt x) (k + 1) := Submodule.smul_mem _ _ (mem_congr ok.hW rfl (by omega))
      obtain ⟨y, hy, hy'⟩ := chk_red S hk ss _ _ h.2 hU' (fun t ht => hS t (by simp [ht])) hlt' (z - (wd K L).d (t • ev K L s.Y))
        (Submodule.sub_mem _ hz (mem_congr ((wd K L).dW hW) rfl (by ring))) fun a ha => by
          rcases bit_or.1 ha with ha | rfl
          · rw [map_sub, hA a ha, map_smul, map_smul, ok.hA a (hlt a ha) ha, smul_zero, sub_zero]
          · rw [map_sub, map_smul, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ ok.hs, sub_self]
      exact ⟨t • ev K L s.Y + y, Submodule.add_mem _ hW hy, by rw [map_add, ← sub_sub]; exact hy'⟩
end good

/-- **The certificate is sound.** -/
theorem good_sound [CharZero K] {L : List Lt} {T : List (Lt × ℕ × ℕ)} {R : List Row} (hT : ct L = T) (hR : rows L 0 = R)
    (hlt : (R.all fun r => Nat.blt r.t (2 ^ L.length)) = true) {x κ : ℕ} {ss : List Step} (h : good L T R x κ ss = true) :
    (wd K L).At (wt x) κ := by
  subst hR hT
  rw [good, bas'_ct] at h
  have hR : ∀ r ∈ rows L 0, r.t < 2 ^ L.length := fun r hr => blt_iff.1 (List.all_eq_true.1 hlt r hr)
  intro k hk z hz dz
  set S := Submodule.span K {v | ∃ s ∈ ss, v = ev K L s.Y} with hS
  have h1 := chk_lead hR S ss 0 0 h (fun y hy => by simp at hy) fun s hs => Submodule.subset_span ⟨s, hs, rfl⟩
  obtain ⟨y, hy, hy'⟩ := chk_red hR S hk ss 0 0 h (fun y hy => by simp at hy) h1 (fun a ha => by simp at ha) z hz
    fun a ha => by simp at ha
  have h2 := (chk_inj hR ss 0 0 h _ hy').2 (by rw [map_sub, dz, (wd K L).dd, sub_zero])
  exact ⟨y, hy, (sub_eq_zero.1 h2).symm⟩

end Cx
end Granular
