import Granular.Table
import Granular.Transport

/-!
# Tables of granular graphs

`tab_sound`: a table of graphs such that all graphs with one vertex less occur earlier, together with certificates for all basic
weights, consists of granular graphs.
-/

namespace Granular
universe u
variable {K : Type u} [Field K]

deriving instance DecidableEq for Lt
deriving instance DecidableEq for Cx.Row

theorem natBeq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- The codes of the weights with digits between `1` and the entries of `ds`. -/
def allW : List ℕ → List ℕ
  | [] => [0]
  | d :: ds => (allW ds).flatMap fun w => (List.range d).map fun j => 16 * w + (j + 1)

theorem mem_allW : ∀ (ds : List ℕ), (∀ d ∈ ds, d < 16) → ∀ ν : ℕ → ℤ, (∀ i < ds.length, 1 ≤ ν i ∧ ν i ≤ ds.getD i 0) →
    (∀ i, ds.length ≤ i → ν i = 0) → ∃ x ∈ allW ds, wt x = ν
  | [], _, ν, _, h => ⟨0, by simp [allW], by rw [wt_zero]; funext i; exact (h i (Nat.zero_le _)).symm⟩
  | d :: ds, hd, ν, h1, h2 => by
    obtain ⟨w, hw, e⟩ := mem_allW ds (fun d h => hd d (by simp [h])) (fun i => ν (i + 1))
      (fun i hi => by simpa using h1 (i + 1) (by simpa using hi)) (fun i hi => h2 (i + 1) (by simpa using hi))
    have h0 : 1 ≤ ν 0 ∧ ν 0 ≤ d := by simpa using h1 0 (by simp)
    have hd0 := hd d (by simp)
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ν 0 = j + 1 := ⟨(ν 0 - 1).toNat, by omega⟩
    refine ⟨16 * w + (j + 1), List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩⟩, ?_⟩
    funext i
    rcases i with _ | i
    · rw [wt, dig, hj]; simp only [Nat.mul_zero, Nat.shiftRight_zero]; omega
    · rw [← congrFun e i, wt, wt, dig, dig]
      have : (16 * w + (j + 1)) >>> (4 * (i + 1)) = w >>> (4 * i) := by
        rw [show 4 * (i + 1) = 4 + 4 * i by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 4]
        congr 1; omega
      rw [this]

/-- An integer coded by a natural number. -/
def toZ (d : ℕ) : ℤ := bif Nat.beq (d % 2) 1 then Int.negSucc (d / 2) else Int.ofNat (d / 2)

def decr : ℕ → ℕ → List (ℤ × ℕ)
  | 0, _ => []
  | k + 1, e => (toZ (e % 65536), (e >>> 16) % 65536) :: decr k (e >>> 32)

/-- The step with the digits `e` in base `2 ^ 16`. -/
def dec (e : ℕ) : Cx.Step := ⟨e % 65536, toZ ((e >>> 16) % 65536), (e >>> 32) % 65536, decr ((e >>> 48) % 65536) (e >>> 64)⟩

/-- Certificates for some weights of the graph number `i`: the word, the numbers of occurrences, the rows, and the codes. -/
structure Chunk where
  i : ℕ
  L : List Lt
  T : List (Lt × ℕ × ℕ)
  R : List Cx.Row
  cs : List (ℕ × ℕ × List ℕ)

def Chunk.ok (c : Chunk) : Bool := decide (Cx.ct c.L = c.T) && decide (Cx.rows c.L 0 = c.R) &&
  (c.R.all fun r => Nat.blt r.t (2 ^ c.L.length)) && c.cs.all fun p => Cx.good c.L c.T c.R p.1 p.2.1 (p.2.2.map dec)

/-- A graph: number of vertices, bits, core vertices, edges and degrees of the core, roots of the leaves. The list `del` gives for
every vertex the graph without it. -/
structure Ent where
  i : ℕ
  n : ℕ
  m : ℕ
  c : ℕ
  es : List (ℕ × ℕ)
  ds : List ℕ
  r : ℕ
  del : List (ℕ × ℕ)

namespace Ent

def word (E : Ent) : List Lt := Cx.word (Cx.acc (dig E.r) E.c (E.n - E.c) []) E.es (List.range E.c)

/-- `(j, e)` describes the graph without the vertex `p`. -/
def delOk (E : Ent) (T : List Ent) (p : ℕ) : Bool :=
  match T.find? fun F => Nat.beq F.i (E.del.getD p (0, 0)).1 with
  | none => false
  | some F => sym F.n F.m && sub F.n F.m E.n E.m (E.del.getD p (0, 0)).2 &&
    ((List.range F.n).all fun k => !Nat.beq (dig (E.del.getD p (0, 0)).2 k) p) &&
    (List.range E.n).all fun x => Nat.beq x p || ((List.range F.n).any fun k => Nat.beq (dig (E.del.getD p (0, 0)).2 k) x) ||
      (List.range E.n).all fun y => Nat.beq y p || !adj E.m x y

def ok (E : Ent) (T : List Ent) : Bool :=
  sym E.n E.m && Nat.ble E.c E.n && isEdges E.c E.m E.es && Nat.beq E.ds.length E.c &&
  ((List.range E.c).all fun p => Nat.beq ((List.range E.n).filter (adj E.m p)).length (E.ds.getD p 0)) &&
  (E.ds.all fun d => Nat.blt d 16) &&
  ((List.range (E.n - E.c)).all fun i => Nat.blt (dig E.r (E.c + i)) E.c && adj E.m (E.c + i) (dig E.r (E.c + i)) &&
    (List.range E.n).all fun y => !adj E.m (E.c + i) y || Nat.beq y (dig E.r (E.c + i))) &&
  (List.range E.n).all (E.delOk T)

theorem del_sound {E : Ent} {T : List Ent} (hT : ∀ F ∈ T, Gr K (gph F.n F.m)) (hs : sym E.n E.m = true) {p : ℕ}
    (h : E.delOk T p = true) : (Cx.gcx K (gN E.n E.m) ((Finset.range E.n).erase p)).Gran := by
  rw [delOk] at h
  split at h
  · exact Bool.noConfusion h
  rename_i F hF
  set e := (E.del.getD p (0, 0)).2
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true',
    natBeq_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have em : Emb (gN E.n E.m) E.n E.m id := ⟨fun i _ j _ h => h, fun i hi j hj => gN_adj hs hi hj⟩
  have em' := em.sub h1 h2
  let g : gph F.n F.m ↪g gN E.n E.m := ⟨⟨fun i => dig e i, fun i j h => Fin.ext (em'.inj i i.isLt j j.isLt h)⟩, fun {i j} => by
    rw [gph_adj h1]; exact em'.adj i i.isLt j j.isLt⟩
  have hB : ∀ x, x ∈ Finset.univ.map g.toEmbedding ↔ ∃ k < F.n, dig e k = x := by
    intro x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, h⟩ => ⟨a, a.isLt, h⟩, fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩⟩
  have hlt : ∀ k < F.n, dig e k < E.n := by
    simp only [Granular.sub, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h2
    exact fun k hk => by simpa [Nat.blt_eq] using h2.1 k hk
  refine Cx.gran_add_isolated (B := Finset.univ.map g.toEmbedding) (fun x hx => ?_) (fun x hx hxB y hy hxy => ?_)
    ((gran_image g).2 (hT F (List.mem_of_find?_eq_some hF)))
  · obtain ⟨k, hk, rfl⟩ := (hB x).1 hx
    refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_range.2 (hlt k hk)⟩
    have := h3 k hk
    rw [h, Nat.beq_refl] at this; exact Bool.noConfusion this
  · obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
    obtain ⟨hy1, hy2⟩ := Finset.mem_erase.1 hy
    rw [Finset.mem_range] at hx2 hy2
    rcases h4 x hx2 with (h | h) | h
    · exact hx1 h
    · exact hxB ((hB x).2 h)
    · rcases h y hy2 with h | h
      · exact hy1 h
      · rw [(gN_adj hs hx2 hy2).1 hxy] at h; exact Bool.noConfusion h

theorem sound {E : Ent} {T : List Ent} (hT : ∀ F ∈ T, Gr K (gph F.n F.m)) (h : E.ok T = true)
    (hw : ∀ x ∈ allW E.ds, ∃ κ, (Cx.wd K E.word).At (wt x) κ) : Gr K (gph E.n E.m) := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Cx.blt_iff, natBeq_iff, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hc : E.c ≤ E.n := Nat.le_of_ble_eq_true h2
  rw [gr_iff_range]
  refine Cx.gran_of_basic (fun p hp => del_sound hT h1 (h8 p (Finset.mem_range.1 hp))) fun μ hμ h0 => ?_
  have hleaf : ∀ i < E.n - E.c, μ (E.c + i) = 1 := by
    intro i hi
    have h := hμ (E.c + i) (Finset.mem_range.2 (by omega))
    have : (Finset.range E.n).filter ((gN E.n E.m).Adj (E.c + i)) ⊆ {dig E.r (E.c + i)} := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
      have hy1 := Finset.mem_range.1 hy1
      refine Finset.mem_singleton.2 (((h7 i hi).2 y hy1).resolve_left ?_)
      rw [(gN_adj h1 (by omega) hy1).1 hy2]; exact fun h => Bool.noConfusion h
    have := Finset.card_le_card this
    rw [Finset.card_singleton] at this
    omega
  obtain ⟨x, hx, ex⟩ := mem_allW E.ds h6 (fun v => if E.c ≤ v ∧ v < E.c + (E.n - E.c) then 0 else μ v) (fun p hp => by
    rw [h4] at hp
    rw [ite_eq_right (by omega)]
    have h := hμ p (Finset.mem_range.2 (by omega))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [← h5 p hp]
    have : (Finset.range E.n).filter ((gN E.n E.m).Adj p) ⊆ ((List.range E.n).filter (adj E.m p)).toFinset := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨by simpa using hy1, (gN_adj h1 (by omega) (Finset.mem_range.1 hy1)).1 hy2⟩
    exact_mod_cast (Finset.card_le_card this).trans (List.toFinset_card_le _)) (fun p hp => by
    rw [h4] at hp
    by_cases h : p < E.n
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega)]; exact h0 p (by simpa using h))
  obtain ⟨κ, hκ⟩ := hw x hx
  rw [ex, word, Cx.wd_word] at hκ
  have key := Cx.leaves_at (K := K) (G := gN E.n E.m) (r := dig E.r) (a := E.c) (E.n - E.c) [] μ κ (fun i hi =>
    ⟨(h7 i hi).1.1, (gN_adj h1 (by omega) (by have := (h7 i hi).1.1; omega)).2 (h7 i hi).1.2, fun y hy hxy =>
      ((h7 i hi).2 y (by omega)).resolve_left (by
        rw [(gN_adj h1 (by omega) (by omega)).1 hxy]; exact fun h => Bool.noConfusion h)⟩) hleaf (by simp)
    (fun k hk => ((Cx.conesL_congr (edges_eqv h1 hc h3) _).exact_iff).2 (hκ k hk))
  rw [show E.c + (E.n - E.c) = E.n by omega] at key
  exact ⟨_, key⟩

end Ent

/-- Every graph is checked with the graphs after it. -/
def tabOk : List Ent → Bool
  | [] => true
  | E :: T => E.ok T && tabOk T

/-- The chunks contain certificates for all basic weights of `E`. -/
def covers (D : List Chunk) (E : Ent) : Bool :=
  (D.all fun c => !Nat.beq c.i E.i || decide (c.L = E.word)) &&
  decide (((D.filter fun c => Nat.beq c.i E.i).flatMap fun c => c.cs.map (·.1)) = allW E.ds)

theorem tab_sound [CharZero K] {D : List Chunk} (hD : ∀ c ∈ D, c.ok = true) : ∀ {T : List Ent}, tabOk T = true →
    (∀ E ∈ T, covers D E = true) → ∀ E ∈ T, Gr K (gph E.n E.m)
  | [], _, _ => by simp
  | E :: T, h, hc => by
    rw [tabOk, Bool.and_eq_true] at h
    have ih := tab_sound hD h.2 fun E hE => hc E (by simp [hE])
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    swap
    · exact ih F hF
    refine F.sound ih h.1 fun x hx => ?_
    have h1 := hc F (by simp)
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1
    rw [← h1.2, List.mem_flatMap] at hx
    obtain ⟨c, hcD, hx⟩ := hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hcD, hi⟩ := List.mem_filter.1 hcD
    have h2 := (h1.1 c hcD).resolve_left (by rw [hi]; exact fun h => Bool.noConfusion h)
    have h3 := hD c hcD
    simp only [Chunk.ok, Bool.and_eq_true, decide_eq_true_eq] at h3
    rw [← h2]
    exact ⟨_, Cx.good_sound h3.1.1.1 h3.1.1.2 h3.1.2 (List.all_eq_true.1 h3.2 p hp)⟩

end Granular
