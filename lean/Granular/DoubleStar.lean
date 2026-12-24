import Granular.Stars

/-!
# Cones commute with the other constructions, and the double star
-/

set_option linter.unusedSimpArgs false

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]
namespace Cx

/-- Exchange of the two middle components. -/
def shuffle (K M : Type*) [Field K] [AddCommGroup M] [Module K M] :
    ((M × M) × (M × M)) ≃ₗ[K] ((M × M) × (M × M)) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem shuffle_apply (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (a b c d : M) :
    shuffle K M ((a, b), (c, d)) = ((a, c), (b, d)) := rfl

def Iso.cone {C D : Cx K V} (w : V) (f : Iso C D) : Iso (C.cone w) (D.cone w) where
  e := LinearEquiv.prodCongr f.e f.e
  hd := by rintro ⟨m, n⟩; change (_, _) = (_, _); simp [f.hd, f.ha]
  ha := by rintro v ⟨m, n⟩; change (_, _) = (_, _); simp [f.ha]
  hW μ k := by rintro ⟨m, n⟩; exact and_congr (f.hW _ _ _) (f.hW _ _ _)

/-- A leaf at `w` and a new vertex `p ≠ w`. -/
def coneV (C : Cx K V) {p w : V} (h : w ≠ p) : Iso ((C.addVertex p).cone w) ((C.cone w).addVertex p) where
  e := shuffle K C.M
  hd := by rintro ⟨⟨a, b⟩, c, d⟩; change ((_, _), (_, _)) = ((_, _), (_, _)); simp [h, add_comm]
  ha := by
    rintro v ⟨⟨a, b⟩, c, d⟩; change _ = ((C.cone w).addVertex p).ann v ((a, c), (b, d))
    by_cases h' : v = p
    · subst h'; change ((_, _), (_, _)) = ((_, _), (_, _)); simp
    · change ((_, _), (_, _)) = ((_, _), (_, _)); simp [h']
  hW := by
    rintro μ k ⟨⟨a, b⟩, c, d⟩; change ((a, c), (b, d)) ∈ _ ↔ _
    simp only [Submodule.mem_prod, sub_right_comm μ (Pi.single p 1)]; tauto

/-- A leaf at `w` and a new edge. -/
def coneE (C : Cx K V) (a b w : V) : Iso ((C.addEdge a b).cone w) ((C.cone w).addEdge a b) where
  e := shuffle K C.M
  hd := by
    rintro ⟨⟨m, n⟩, r, s⟩; change ((_, _), (_, _)) = ((_, _), (_, _)); simp; abel
  ha := by rintro v ⟨⟨m, n⟩, r, s⟩; change ((_, _), (_, _)) = ((_, _), (_, _)); simp
  hW := by
    rintro μ k ⟨⟨m, n⟩, r, s⟩; change ((m, r), (n, s)) ∈ _ ↔ _
    simp only [Submodule.mem_prod]
    rw [show μ - Pi.single a 1 - Pi.single b 1 - Pi.single w 1 = μ - Pi.single w 1 - Pi.single a 1 - Pi.single b 1 by abel]
    tauto

/-- Leaves at `w` and at `u`. -/
def coneC (C : Cx K V) (u w : V) : Iso ((C.cone u).cone w) ((C.cone w).cone u) where
  e := shuffle K C.M
  hd := by rintro ⟨⟨m, n⟩, r, s⟩; change ((_, _), (_, _)) = ((_, _), (_, _)); simp; abel
  ha := by rintro v ⟨⟨m, n⟩, r, s⟩; change ((_, _), (_, _)) = ((_, _), (_, _)); simp
  hW := by
    rintro μ k ⟨⟨m, n⟩, r, s⟩; change ((m, r), (n, s)) ∈ _ ↔ _
    simp only [Submodule.mem_prod, sub_right_comm μ (Pi.single u 1)]; tauto

def coneHang (C : Cx K V) {p w : V} (h : w ≠ p) (r : V) : Iso ((C.hang p r).cone w) ((C.cone w).hang p r) :=
  (coneE _ p r w).trans ((coneV C h).addEdge p r)

def conesHang (C : Cx K V) {p w : V} (h : w ≠ p) (r : V) : (a : ℕ) → Iso ((C.hang p r).cones w a) ((C.cones w a).hang p r)
  | 0 => Iso.refl _
  | a + 1 => ((conesHang C h r a).cone w).trans (coneHang _ h r)

def conesC (C : Cx K V) (u w : V) : (a : ℕ) → Iso ((C.cones u a).cone w) ((C.cone w).cones u a)
  | 0 => Iso.refl _
  | a + 1 => (coneC _ u w).trans ((conesC C u w a).cone u)

theorem Free.addVertex {p q : V} {C : Cx K V} (h : C.Free p) (hpq : p ≠ q) : (C.addVertex q).Free p where
  ann0 := by rintro ⟨m, n⟩; simp [hpq, h.ann0]
  W0 := by
    rintro μ k ⟨m, n⟩ ⟨hm, hn⟩ h0
    exact Prod.ext (h.W0 hm h0) (h.W0 hn (by simpa [hpq] using h0))

theorem Free.addEdge {p a b : V} {C : Cx K V} (h : C.Free p) (ha : p ≠ a) (hb : p ≠ b) : (C.addEdge a b).Free p where
  ann0 := by rintro ⟨m, n⟩; simp [h.ann0]
  W0 := by
    rintro μ k ⟨m, n⟩ ⟨hm, hn⟩ h0
    exact Prod.ext (h.W0 hm h0) (h.W0 hn (by simpa [ha, hb] using h0))

theorem Free.cone {p w : V} {C : Cx K V} (h : C.Free p) (hpw : p ≠ w) : (C.cone w).Free p where
  ann0 := by rintro ⟨m, n⟩; simp [h.ann0]
  W0 := by
    rintro μ k ⟨m, n⟩ ⟨hm, hn⟩ h0
    exact Prod.ext (h.W0 hm h0) (h.W0 hn (by simpa [hpw] using h0))

theorem Free.cones {p w : V} {C : Cx K V} (h : C.Free p) (hpw : p ≠ w) : ∀ a, (C.cones w a).Free p
  | 0 => h
  | a + 1 => (h.cones hpw a).cone hpw

theorem Free.hang {p q w : V} {C : Cx K V} (h : C.Free p) (hpq : p ≠ q) (hpw : p ≠ w) : (C.hang q w).Free p :=
  (h.addVertex hpq).addEdge hpq hpw

theorem pt_zero {μ : V → ℤ} {k : ℤ} (h : ¬ (μ = 0 ∧ k = 0)) {m : (pt : Cx K V).M} (hm : m ∈ (pt : Cx K V).W μ k) :
    m = 0 := by
  have e : (pt : Cx K V).W μ k = ⊥ := by simp [pt, h]; rfl
  rw [e] at hm
  exact (Submodule.mem_bot K).1 hm

theorem free_pt (p : V) : (pt : Cx K V).Free p where
  ann0 := fun _ => rfl
  W0 := by
    intro μ k m hm h
    exact pt_zero (fun h' => h (by rw [h'.1]; rfl)) hm

theorem gran_pt : (pt : Cx K V).Gran := by
  refine fun μ => ⟨0, fun k hk z hz _ => ?_⟩
  exact ⟨0, Submodule.zero_mem _, by rw [pt_zero (fun h => hk h.2) hz, map_zero]⟩

section
variable {X : Cx K V} {w : V} {ν : V → ℤ} {κ l : ℤ}

/-- An isolated vertex. -/
theorem vertex_at (hw : X.Free w) (H : X.At (ν - Pi.single w (ν w)) κ) (h0 : ν w = 0 → l = κ) (h1 : ν w = 1 → l = κ + 1) :
    (X.addVertex w).At ν l := by
  intro k hk
  refine exact_of_str_zero (u := w) ?_
  by_cases e0 : ν w = 0
  · exact star_zero hw le_rfl e0 (H.exact (k := k) (by rw [← h0 e0]; exact hk) (by simp [e0]) rfl)
  by_cases e1 : ν w = 1
  · refine star_top hw (t := 0) (by simpa using e1) (by simp) (H.exact (k := k - 1) (by have := h1 e1; omega) ?_ rfl)
    rw [e1, sub_sub, ← Pi.single_add]; rfl
  · exact star_out hw (by omega)

/-- An isolated vertex with one leaf. -/
theorem cone_vertex_at (hw : X.Free w) (H : X.At (ν - Pi.single w (ν w)) κ) (h0 : ν w = 0 → l = κ)
    (h2 : ν w = 2 → l = κ + 1) : ((X.addVertex w).cone w).At ν l := by
  have hK : ∀ m : ℕ, 0 < m → m ≤ 1 → (m : K) ≠ 0 := fun m h1 h2 => by
    obtain rfl : m = 1 := by omega
    simp
  intro k hk
  refine exact_cones (a := 1) hK fun i hi => ?_
  obtain rfl : i = 0 := by omega
  rw [show ((1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) = 1 by norm_num, show ν - Pi.single w ((0 : ℕ) : ℤ) = ν by simp]
  by_cases e0 : ν w = 0
  · exact star_zero hw (by omega) e0 (H.exact (k := k) (by rw [← h0 e0]; exact hk) (by simp [e0]) rfl)
  by_cases e1 : ν w = 1
  · exact star_mid hw (t := 0) (by simpa using e1) (by simp)
  by_cases e2 : ν w = 2
  · refine star_top hw (t := 1) (by rw [e2]; rfl) (by simp) (H.exact (k := k - 1) (by have := h2 e2; omega) ?_ rfl)
    rw [e2, sub_sub, ← Pi.single_add]; rfl
  · exact star_out hw (by omega)

theorem sub_single_self (ν : V → ℤ) (w : V) (j : ℤ) :
    (ν - Pi.single w j) - Pi.single w ((ν - Pi.single w j : V → ℤ) w) = ν - Pi.single w (ν w) := by
  simp only [Pi.sub_apply, Pi.single_eq_same]
  rw [sub_sub, ← Pi.single_add]; congr 2; ring

theorem two_cone_vertex (hw : X.Free w) (H : X.Gran) : ((X.addVertex w).cone w).Two w := by
  intro ν
  obtain ⟨κ, h⟩ := H (ν - Pi.single w (ν w))
  have h' : X.At ((ν - Pi.single w 1) - Pi.single w ((ν - Pi.single w 1 : V → ℤ) w)) κ := by rwa [sub_single_self]
  refine ⟨if ν w = 0 then κ else if ν w = 3 then κ + 2 else κ + 1, cone_vertex_at hw h ?_ ?_, cone_vertex_at hw h' ?_ ?_⟩
  · intro e; simp [e]
  · intro e; simp [e]
  · intro e
    have e : ν w = 1 := by simp at e; omega
    simp [e]
  · intro e
    have e : ν w = 3 := by simp at e; omega
    simp [e]; ring

end

/-- `u - w - v` with `a` leaves at `u` and `b` leaves at `v`. -/
theorem gran_double {X : Cx K V} {u v w : V} {a b : ℕ} (hK2 : ((X.addVertex w).cones w 2).Gran)
    (hKa : ∀ m : ℕ, 0 < m → m ≤ a → (m : K) ≠ 0) (hKb : ∀ m : ℕ, 0 < m → m ≤ b → (m : K) ≠ 0)
    (hu : X.Free u) (hv : X.Free v) (hw : X.Free w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (H : X.Gran) :
    ((((X.addVertex w).hang v w).cones v b).hang u w |>.cones u a).Gran := by
  have hvY : (X.addVertex w).Free v := hv.addVertex hvw
  have hYT := two_cone_vertex hw H
  refine gran_hang hKa (((hu.addVertex huw).hang huv huw).cones huv b) huw.symm ?_ ?_
  · intro ν
    obtain ⟨κ, h⟩ := H (ν - Pi.single v (ν v) - Pi.single w ((ν - Pi.single v (ν v) : V → ℤ) w))
    set ν' := ν - Pi.single v (ν v) with hν'
    have hs : (ν - Pi.single w 1 : V → ℤ) v = ν v := by simp [hvw]
    have e2 : ν' - Pi.single w 1 = (ν - Pi.single w 1) - Pi.single v ((ν - Pi.single w 1 : V → ℤ) v) := by
      rw [hs, hν']; abel
    have h1 : X.At ((ν' - Pi.single w 1) - Pi.single w ((ν' - Pi.single w 1 : V → ℤ) w)) κ := by rwa [sub_single_self]
    have h2 : X.At ((ν' - Pi.single w 1 - Pi.single w 1) -
        Pi.single w ((ν' - Pi.single w 1 - Pi.single w 1 : V → ℤ) w)) κ := by rwa [sub_single_self, sub_single_self]
    have y0 : (X.addVertex w).At ν' (κ + ν' w) := vertex_at hw h (by intro e; simp [e]) (by intro e; simp [e])
    have y1 : (X.addVertex w).At (ν' - Pi.single w 1) (κ + ν' w - 1) :=
      vertex_at hw h1 (by intro e; simp at e; omega) (by intro e; simp at e; omega)
    have y2 : (X.addVertex w).At (ν' - Pi.single w 1 - Pi.single w 1) (κ + ν' w - 1 - 1) :=
      vertex_at hw h2 (by intro e; simp at e; omega) (by intro e; simp at e; omega)
    rcases lt_trichotomy (2 * ν v) (b + 2) with c | c | c
    · exact ⟨_, hang_at_low hKb hvY hvw.symm (by omega) hν' y0 y1, hang_at_low hKb hvY hvw.symm (by omega) e2 y1 y2⟩
    · obtain ⟨l, z0, z1⟩ := hYT ν'
      refine ⟨l + 1, hang_at_mid hKb hvY hvw.symm c hν' z0, ?_⟩
      have := hang_at_mid hKb hvY hvw.symm (by rw [hs]; exact c) e2 z1
      rwa [show l + 1 - 1 = l - 1 + 1 by ring]
    · refine ⟨κ + ν' w + 1, hang_at_high hKb hvY hvw.symm (by omega) hν' y0 y1, ?_⟩
      have := hang_at_high hKb hvY hvw.symm (by rw [hs]; omega) e2 y1 y2
      rwa [show κ + ν' w + 1 - 1 = κ + ν' w - 1 + 1 by ring]
  · rw [(conesC _ v w b).gran_iff]
    have i : Iso ((((X.addVertex w).hang v w).cone w).cones v b) (((X.addVertex w).cone w).hang v w |>.cones v b) := by
      have := coneHang (X.addVertex w) (p := v) hvw.symm w
      clear hYT hvY hK2 hKa hKb
      induction b with
      | zero => exact this
      | succ b ih => exact ih.cone v
    rw [i.gran_iff]
    exact gran_hang hKb (hvY.cone hvw) hvw.symm hYT hK2

end Cx
end Granular
