import Granular.Table

/-!
# Certificates for graphs that are not granular

A weight with homology in two degrees. In each degree there are a cycle and a functional that vanishes on the boundaries and not on
the cycle.
-/

namespace Granular
universe u
variable {K : Type u} [Field K]

structure BadCert where
  n : ℕ
  m : ℕ
  es : List (ℕ × ℕ)
  x : ℕ
  k₁ : ℕ
  k₂ : ℕ
  z₁ : List (ℤ × ℕ)
  f₁ : List (ℤ × ℕ)
  z₂ : List (ℤ × ℕ)
  f₂ : List (ℤ × ℕ)

namespace BadCert

def word (b : BadCert) : List Lt := Cx.word [] b.es (List.range b.n)

def ok (b : BadCert) : Bool :=
  sym b.n b.m && isEdges b.n b.m b.es && !Nat.beq b.k₁ b.k₂ && Cx.bad b.word (Cx.rows b.word 0) b.x b.k₁ b.z₁ b.f₁ &&
    Cx.bad b.word (Cx.rows b.word 0) b.x b.k₂ b.z₂ b.f₂

theorem sound [CharZero K] {b : BadCert} (h : b.ok = true) : ¬ Gr K (gph b.n b.m) := by
  simp only [ok, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  intro H
  rw [gr_iff_range, (edges_eqv h1 le_rfl h2).gran_iff] at H
  obtain ⟨κ, hκ⟩ := H (wt b.x)
  have e : Cx.wd K b.word = Cx.gr Cx.pt (List.range b.n) b.es := Cx.wd_word _ _ _
  rw [← e] at hκ
  have h6 : (b.k₁ : ℤ) = κ := by by_contra h; exact Cx.bad_sound rfl h4 (hκ _ h)
  have h7 : (b.k₂ : ℤ) = κ := by by_contra h; exact Cx.bad_sound rfl h5 (hκ _ h)
  have : b.k₁ = b.k₂ := by exact_mod_cast h6.trans h7.symm
  rw [this, Nat.beq_refl] at h3
  exact Bool.noConfusion h3

end BadCert
end Granular
