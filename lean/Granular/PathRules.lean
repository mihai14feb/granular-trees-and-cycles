import Granular.Complex

/-!
# Local rules for two adjacent inner vertices of a path

Let `p`, `q` be adjacent vertices of degree two, `a` the other neighbour of `p` and `b` the other neighbour of `q`. For
the weights `(1, 1)`, `(1, 2)`, `(2, 1)`, `(2, 2)` of `(p, q)` the piece of the complex is homotopy equivalent to the
piece of a graph with fewer vertices:

* `(1, 1)`: `q` is removed and `p`, now joined to `b`, gets weight `2`;
* `(1, 2)` and `(2, 1)`: `p` and `q` are removed, and `a`, `b` are joined by an edge;
* `(2, 2)`: `q` is removed and `p`, now joined to `b`, gets weight `1`.

Each rule is proved in both directions, by explicit elimination of one pair of cancelling components. Here `a = b` and
parallel edges are allowed. The complex `R` of the rest of the graph is arbitrary.
-/

namespace Granular
universe u v
variable {K : Type u} {V : Type v} [Field K] [DecidableEq V]
namespace Cx

/-- One inner vertex `p` between `a` and `b`. -/
abbrev inner1 (R : Cx K V) (a p b : V) : Cx K V := ((R.addVertex p).addEdge p b).addEdge a p

/-- Two adjacent inner vertices `p`, `q` between `a` and `b`. -/
abbrev inner2 (R : Cx K V) (a p q b : V) : Cx K V :=
  ((((R.addVertex q).addVertex p).addEdge q b).addEdge p q).addEdge a p

set_option hygiene false in
local macro "kill" h:ident : tactic => `(tactic| (first
  | (refine hp.W0 $h ?_
     simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, h1, h2]
     done)
  | (refine hq.W0 $h ?_
     simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, h1, h2]
     done)))

local macro "wt " h:term : tactic => `(tactic| exact mem_congr $h (by abel) (by ring))

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Weights `(1, 1)`: from one inner vertex of weight `2` to two inner vertices. -/
theorem rule11 {R : Cx K V} {a p q b : V} (hp : R.Free p) (hq : R.Free q) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) {μ : V → ℤ} (h1 : μ p = 1) (h2 : μ q = 1) {k : ℤ}
    (H : (R.inner1 a p b).Exact (μ + Pi.single p 1 - Pi.single q 1) (k)) : (R.inner2 a p q b).Exact (μ) (k) := by
  have hab : ∀ m, R.ann b (R.ann a m) = -R.ann a (R.ann b m) := R.aa b a
  intro z hz dz
  obtain ⟨⟨⟨⟨⟨u00000, u00001⟩, ⟨u00010, pq⟩⟩, ⟨⟨u00100, u00101⟩, ⟨p3, u00111⟩⟩⟩, ⟨⟨⟨c2, u01001⟩, ⟨u01010, u01011⟩⟩, ⟨⟨u01100, u01101⟩, ⟨u01110, u01111⟩⟩⟩⟩, ⟨⟨⟨⟨u10000, q1⟩, ⟨u10010, u10011⟩⟩, ⟨⟨c13, u10101⟩, ⟨u10110, u10111⟩⟩⟩, ⟨⟨⟨u11000, u11001⟩, ⟨u11010, u11011⟩⟩, ⟨⟨u11100, u11101⟩, ⟨u11110, u11111⟩⟩⟩⟩⟩ := z
  simp only [Submodule.mem_prod] at hz
  obtain ⟨⟨⟨⟨⟨m_u00000, m_u00001⟩, ⟨m_u00010, m_pq⟩⟩, ⟨⟨m_u00100, m_u00101⟩, ⟨m_p3, m_u00111⟩⟩⟩, ⟨⟨⟨m_c2, m_u01001⟩, ⟨m_u01010, m_u01011⟩⟩, ⟨⟨m_u01100, m_u01101⟩, ⟨m_u01110, m_u01111⟩⟩⟩⟩, ⟨⟨⟨⟨m_u10000, m_q1⟩, ⟨m_u10010, m_u10011⟩⟩, ⟨⟨m_c13, m_u10101⟩, ⟨m_u10110, m_u10111⟩⟩⟩, ⟨⟨⟨m_u11000, m_u11001⟩, ⟨m_u11010, m_u11011⟩⟩, ⟨⟨m_u11100, m_u11101⟩, ⟨m_u11110, m_u11111⟩⟩⟩⟩⟩ := hz
  obtain rfl : u00000 = 0 := by kill m_u00000
  obtain rfl : u00001 = 0 := by kill m_u00001
  obtain rfl : u00010 = 0 := by kill m_u00010
  obtain rfl : u00100 = 0 := by kill m_u00100
  obtain rfl : u00101 = 0 := by kill m_u00101
  obtain rfl : u00111 = 0 := by kill m_u00111
  obtain rfl : u01001 = 0 := by kill m_u01001
  obtain rfl : u01010 = 0 := by kill m_u01010
  obtain rfl : u01011 = 0 := by kill m_u01011
  obtain rfl : u01100 = 0 := by kill m_u01100
  obtain rfl : u01101 = 0 := by kill m_u01101
  obtain rfl : u01110 = 0 := by kill m_u01110
  obtain rfl : u01111 = 0 := by kill m_u01111
  obtain rfl : u10000 = 0 := by kill m_u10000
  obtain rfl : u10010 = 0 := by kill m_u10010
  obtain rfl : u10011 = 0 := by kill m_u10011
  obtain rfl : u10101 = 0 := by kill m_u10101
  obtain rfl : u10110 = 0 := by kill m_u10110
  obtain rfl : u10111 = 0 := by kill m_u10111
  obtain rfl : u11000 = 0 := by kill m_u11000
  obtain rfl : u11001 = 0 := by kill m_u11001
  obtain rfl : u11010 = 0 := by kill m_u11010
  obtain rfl : u11011 = 0 := by kill m_u11011
  obtain rfl : u11100 = 0 := by kill m_u11100
  obtain rfl : u11101 = 0 := by kill m_u11101
  obtain rfl : u11110 = 0 := by kill m_u11110
  obtain rfl : u11111 = 0 := by kill m_u11111
  have e0 : pq = -R.d c2 := by
    have := congrArg (fun w => w.1.2.1.1.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  subst e0
  have e1 : R.d p3 = -R.ann b (R.d c2) := by
    have := congrArg (fun w => w.1.1.2.2.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have e2 : R.d q1 = -R.ann a (R.d c2) := by
    have := congrArg (fun w => w.2.1.1.1.2) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have e3 : R.d c13 = -R.ann b q1 - R.ann a p3 := by
    have := congrArg (fun w => w.2.1.2.1.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  obtain ⟨w, hw, dw⟩ := H (((0, 0), (0, p3 - R.ann b c2)), ((0, q1 - R.ann a c2), (c13, 0))) (by
    refine ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, ?_⟩⟩, ⟨⟨Submodule.zero_mem _, ?_⟩, ⟨?_, Submodule.zero_mem _⟩⟩⟩
    · exact Submodule.sub_mem _ (mem_congr m_p3 (by abel) (by ring)) (mem_congr (R.aW b m_c2) (by abel) (by ring))
    · exact Submodule.sub_mem _ (mem_congr m_q1 (by abel) (by ring)) (mem_congr (R.aW a m_c2) (by abel) (by ring))
    · wt m_c13
    ) (by
    first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3]; (repeat' apply And.intro) <;> module))
  obtain ⟨⟨⟨u000, u001⟩, ⟨u010, x3⟩⟩, ⟨⟨u100, x1⟩, ⟨y13, u111⟩⟩⟩ := w
  simp only [Submodule.mem_prod] at hw
  obtain ⟨⟨⟨m_u000, m_u001⟩, ⟨m_u010, m_x3⟩⟩, ⟨⟨m_u100, m_x1⟩, ⟨m_y13, m_u111⟩⟩⟩ := hw
  obtain rfl : u000 = 0 := by kill m_u000
  obtain rfl : u001 = 0 := by kill m_u001
  obtain rfl : u010 = 0 := by kill m_u010
  obtain rfl : u100 = 0 := by kill m_u100
  obtain rfl : u111 = 0 := by kill m_u111
  have g1 : R.d x1 = q1 - R.ann a c2 := by
    have := congrArg (fun w => w.2.1.2) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g2 : R.d x3 = p3 - R.ann b c2 := by
    have := congrArg (fun w => w.1.2.2) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g3 : R.d y13 = c13 - R.ann b x1 - R.ann a x3 := by
    have := congrArg (fun w => w.2.2.1) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  refine ⟨(((((0, 0), (0, -c2)), ((0, 0), (x3, 0))), (((0, 0), (0, 0)), ((0, 0), (0, 0)))), ((((0, x1), (0, 0)), ((y13, 0), (0, 0))), (((0, 0), (0, 0)), ((0, 0), (0, 0))))), ⟨⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, ?_⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨?_, Submodule.zero_mem _⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩, ⟨⟨⟨⟨Submodule.zero_mem _, ?_⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨?_, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩⟩, ?_⟩
  · exact Submodule.neg_mem _ (mem_congr m_c2 (by abel) (by ring))
  · wt m_x3
  · wt m_x1
  · wt m_y13
  · first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3, g1, g2, g3]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3, g1, g2, g3]; (repeat' apply And.intro) <;> module)

/-- Weights `(1, 1)`: from two inner vertices to one inner vertex of weight `2`. -/
theorem rule11_symm {R : Cx K V} {a p q b : V} (hp : R.Free p) (hq : R.Free q) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) {μ : V → ℤ} (h1 : μ p = 1) (h2 : μ q = 1) {k : ℤ}
    (H : (R.inner2 a p q b).Exact (μ) (k)) : (R.inner1 a p b).Exact (μ + Pi.single p 1 - Pi.single q 1) (k) := by
  have hab : ∀ m, R.ann b (R.ann a m) = -R.ann a (R.ann b m) := R.aa b a
  intro z hz dz
  obtain ⟨⟨⟨u000, u001⟩, ⟨u010, x3⟩⟩, ⟨⟨u100, x1⟩, ⟨y13, u111⟩⟩⟩ := z
  simp only [Submodule.mem_prod] at hz
  obtain ⟨⟨⟨m_u000, m_u001⟩, ⟨m_u010, m_x3⟩⟩, ⟨⟨m_u100, m_x1⟩, ⟨m_y13, m_u111⟩⟩⟩ := hz
  obtain rfl : u000 = 0 := by kill m_u000
  obtain rfl : u001 = 0 := by kill m_u001
  obtain rfl : u010 = 0 := by kill m_u010
  obtain rfl : u100 = 0 := by kill m_u100
  obtain rfl : u111 = 0 := by kill m_u111
  have e1 : R.d x1 = 0 := by
    have := congrArg (fun w => w.2.1.2) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have e2 : R.d x3 = 0 := by
    have := congrArg (fun w => w.1.2.2) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have e3 : R.d y13 = -R.ann b x1 - R.ann a x3 := by
    have := congrArg (fun w => w.2.2.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  obtain ⟨w, hw, dw⟩ := H (((((0, 0), (0, 0)), ((0, 0), (x3, 0))), (((0, 0), (0, 0)), ((0, 0), (0, 0)))), ((((0, x1), (0, 0)), ((y13, 0), (0, 0))), (((0, 0), (0, 0)), ((0, 0), (0, 0))))) (by
    refine ⟨⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨?_, Submodule.zero_mem _⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩, ⟨⟨⟨⟨Submodule.zero_mem _, ?_⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨?_, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩⟩
    · wt m_x3
    · wt m_x1
    · wt m_y13
    ) (by
    first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3]; (repeat' apply And.intro) <;> module))
  obtain ⟨⟨⟨⟨⟨u00000, u00001⟩, ⟨u00010, pq⟩⟩, ⟨⟨u00100, u00101⟩, ⟨p3, u00111⟩⟩⟩, ⟨⟨⟨c2, u01001⟩, ⟨u01010, u01011⟩⟩, ⟨⟨u01100, u01101⟩, ⟨u01110, u01111⟩⟩⟩⟩, ⟨⟨⟨⟨u10000, q1⟩, ⟨u10010, u10011⟩⟩, ⟨⟨c13, u10101⟩, ⟨u10110, u10111⟩⟩⟩, ⟨⟨⟨u11000, u11001⟩, ⟨u11010, u11011⟩⟩, ⟨⟨u11100, u11101⟩, ⟨u11110, u11111⟩⟩⟩⟩⟩ := w
  simp only [Submodule.mem_prod] at hw
  obtain ⟨⟨⟨⟨⟨m_u00000, m_u00001⟩, ⟨m_u00010, m_pq⟩⟩, ⟨⟨m_u00100, m_u00101⟩, ⟨m_p3, m_u00111⟩⟩⟩, ⟨⟨⟨m_c2, m_u01001⟩, ⟨m_u01010, m_u01011⟩⟩, ⟨⟨m_u01100, m_u01101⟩, ⟨m_u01110, m_u01111⟩⟩⟩⟩, ⟨⟨⟨⟨m_u10000, m_q1⟩, ⟨m_u10010, m_u10011⟩⟩, ⟨⟨m_c13, m_u10101⟩, ⟨m_u10110, m_u10111⟩⟩⟩, ⟨⟨⟨m_u11000, m_u11001⟩, ⟨m_u11010, m_u11011⟩⟩, ⟨⟨m_u11100, m_u11101⟩, ⟨m_u11110, m_u11111⟩⟩⟩⟩⟩ := hw
  obtain rfl : u00000 = 0 := by kill m_u00000
  obtain rfl : u00001 = 0 := by kill m_u00001
  obtain rfl : u00010 = 0 := by kill m_u00010
  obtain rfl : u00100 = 0 := by kill m_u00100
  obtain rfl : u00101 = 0 := by kill m_u00101
  obtain rfl : u00111 = 0 := by kill m_u00111
  obtain rfl : u01001 = 0 := by kill m_u01001
  obtain rfl : u01010 = 0 := by kill m_u01010
  obtain rfl : u01011 = 0 := by kill m_u01011
  obtain rfl : u01100 = 0 := by kill m_u01100
  obtain rfl : u01101 = 0 := by kill m_u01101
  obtain rfl : u01110 = 0 := by kill m_u01110
  obtain rfl : u01111 = 0 := by kill m_u01111
  obtain rfl : u10000 = 0 := by kill m_u10000
  obtain rfl : u10010 = 0 := by kill m_u10010
  obtain rfl : u10011 = 0 := by kill m_u10011
  obtain rfl : u10101 = 0 := by kill m_u10101
  obtain rfl : u10110 = 0 := by kill m_u10110
  obtain rfl : u10111 = 0 := by kill m_u10111
  obtain rfl : u11000 = 0 := by kill m_u11000
  obtain rfl : u11001 = 0 := by kill m_u11001
  obtain rfl : u11010 = 0 := by kill m_u11010
  obtain rfl : u11011 = 0 := by kill m_u11011
  obtain rfl : u11100 = 0 := by kill m_u11100
  obtain rfl : u11101 = 0 := by kill m_u11101
  obtain rfl : u11110 = 0 := by kill m_u11110
  obtain rfl : u11111 = 0 := by kill m_u11111
  have g1 : pq = -R.d c2 := by
    have := congrArg (fun w => w.1.2.1.1.1) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g2 : R.d p3 = x3 + R.ann b pq := by
    have := congrArg (fun w => w.1.1.2.2.1) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g3 : R.d q1 = x1 + R.ann a pq := by
    have := congrArg (fun w => w.2.1.1.1.2) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g4 : R.d c13 = y13 - R.ann b q1 - R.ann a p3 := by
    have := congrArg (fun w => w.2.1.2.1.1) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  refine ⟨(((0, 0), (0, p3 - R.ann b c2)), ((0, q1 - R.ann a c2), (c13, 0))), ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, ?_⟩⟩, ⟨⟨Submodule.zero_mem _, ?_⟩, ⟨?_, Submodule.zero_mem _⟩⟩⟩, ?_⟩
  · exact Submodule.sub_mem _ (mem_congr m_p3 (by abel) (by ring)) (mem_congr (R.aW b m_c2) (by abel) (by ring))
  · exact Submodule.sub_mem _ (mem_congr m_q1 (by abel) (by ring)) (mem_congr (R.aW a m_c2) (by abel) (by ring))
  · wt m_c13
  · first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3, g1, g2, g3, g4]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3, g1, g2, g3, g4]; (repeat' apply And.intro) <;> module)

/-- Weights `(1, 2)`: from the edge `ab` to two inner vertices. -/
theorem rule12 {R : Cx K V} {a p q b : V} (hp : R.Free p) (hq : R.Free q) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) {μ : V → ℤ} (h1 : μ p = 1) (h2 : μ q = 2) {k : ℤ}
    (H : (R.addEdge a b).Exact (μ - Pi.single p 1 - Pi.single q 1 - Pi.single q 1) (k - 2)) : (R.inner2 a p q b).Exact (μ) (k) := by
  have hab : ∀ m, R.ann b (R.ann a m) = -R.ann a (R.ann b m) := R.aa b a
  intro z hz dz
  obtain ⟨⟨⟨⟨⟨u00000, u00001⟩, ⟨u00010, u00011⟩⟩, ⟨⟨u00100, u00101⟩, ⟨u00110, pq3⟩⟩⟩, ⟨⟨⟨u01000, c2q⟩, ⟨u01010, u01011⟩⟩, ⟨⟨c23, u01101⟩, ⟨u01110, u01111⟩⟩⟩⟩, ⟨⟨⟨⟨u10000, u10001⟩, ⟨u10010, u10011⟩⟩, ⟨⟨u10100, c1q3⟩, ⟨u10110, u10111⟩⟩⟩, ⟨⟨⟨u11000, u11001⟩, ⟨u11010, u11011⟩⟩, ⟨⟨u11100, u11101⟩, ⟨u11110, u11111⟩⟩⟩⟩⟩ := z
  simp only [Submodule.mem_prod] at hz
  obtain ⟨⟨⟨⟨⟨m_u00000, m_u00001⟩, ⟨m_u00010, m_u00011⟩⟩, ⟨⟨m_u00100, m_u00101⟩, ⟨m_u00110, m_pq3⟩⟩⟩, ⟨⟨⟨m_u01000, m_c2q⟩, ⟨m_u01010, m_u01011⟩⟩, ⟨⟨m_c23, m_u01101⟩, ⟨m_u01110, m_u01111⟩⟩⟩⟩, ⟨⟨⟨⟨m_u10000, m_u10001⟩, ⟨m_u10010, m_u10011⟩⟩, ⟨⟨m_u10100, m_c1q3⟩, ⟨m_u10110, m_u10111⟩⟩⟩, ⟨⟨⟨m_u11000, m_u11001⟩, ⟨m_u11010, m_u11011⟩⟩, ⟨⟨m_u11100, m_u11101⟩, ⟨m_u11110, m_u11111⟩⟩⟩⟩⟩ := hz
  obtain rfl : u00000 = 0 := by kill m_u00000
  obtain rfl : u00001 = 0 := by kill m_u00001
  obtain rfl : u00010 = 0 := by kill m_u00010
  obtain rfl : u00011 = 0 := by kill m_u00011
  obtain rfl : u00100 = 0 := by kill m_u00100
  obtain rfl : u00101 = 0 := by kill m_u00101
  obtain rfl : u00110 = 0 := by kill m_u00110
  obtain rfl : u01000 = 0 := by kill m_u01000
  obtain rfl : u01010 = 0 := by kill m_u01010
  obtain rfl : u01011 = 0 := by kill m_u01011
  obtain rfl : u01101 = 0 := by kill m_u01101
  obtain rfl : u01110 = 0 := by kill m_u01110
  obtain rfl : u01111 = 0 := by kill m_u01111
  obtain rfl : u10000 = 0 := by kill m_u10000
  obtain rfl : u10001 = 0 := by kill m_u10001
  obtain rfl : u10010 = 0 := by kill m_u10010
  obtain rfl : u10011 = 0 := by kill m_u10011
  obtain rfl : u10100 = 0 := by kill m_u10100
  obtain rfl : u10110 = 0 := by kill m_u10110
  obtain rfl : u10111 = 0 := by kill m_u10111
  obtain rfl : u11000 = 0 := by kill m_u11000
  obtain rfl : u11001 = 0 := by kill m_u11001
  obtain rfl : u11010 = 0 := by kill m_u11010
  obtain rfl : u11011 = 0 := by kill m_u11011
  obtain rfl : u11100 = 0 := by kill m_u11100
  obtain rfl : u11101 = 0 := by kill m_u11101
  obtain rfl : u11110 = 0 := by kill m_u11110
  obtain rfl : u11111 = 0 := by kill m_u11111
  have e0 : pq3 = R.d c23 + R.ann b c2q := by
    have := congrArg (fun w => w.1.2.2.1.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  subst e0
  have e1 : R.d c2q = 0 := by
    have := congrArg (fun w => w.1.2.1.1.2) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have e2 : R.d c1q3 = -R.ann a (R.d c23) - R.ann a (R.ann b c2q) := by
    have := congrArg (fun w => w.2.1.2.1.2) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  obtain ⟨w, hw, dw⟩ := H (c2q, -c1q3 + R.ann a c23) (by
    refine ⟨?_, ?_⟩
    · wt m_c2q
    · exact Submodule.add_mem _ (Submodule.neg_mem _ (mem_congr (m_c1q3) (by abel) (by ring))) (mem_congr (R.aW a m_c23) (by abel) (by ring))
    ) (by
    first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2]; (repeat' apply And.intro) <;> module))
  obtain ⟨m, n⟩ := w
  simp only [Submodule.mem_prod] at hw
  obtain ⟨m_m, m_n⟩ := hw
  have g1 : R.d m = c2q := by
    have := congrArg (fun w => w.1) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g2 : R.d n = R.ann a (R.ann b m) + c1q3 - R.ann a c23 := by
    have := congrArg (fun w => w.2) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  refine ⟨(((((0, 0), (0, 0)), ((0, 0), (0, R.ann b m - c23))), (((0, m), (0, 0)), ((0, 0), (0, 0)))), ((((0, 0), (0, 0)), ((0, -n), (0, 0))), (((0, 0), (0, 0)), ((0, 0), (0, 0))))), ⟨⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, ?_⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, ?_⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩, ⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, ?_⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩⟩, ?_⟩
  · exact Submodule.sub_mem _ (mem_congr (R.aW b m_m) (by abel) (by ring)) (mem_congr (m_c23) (by abel) (by ring))
  · wt m_m
  · exact Submodule.neg_mem _ (mem_congr (m_n) (by abel) (by ring))
  · first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, g1, g2]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, g1, g2]; (repeat' apply And.intro) <;> module)

/-- Weights `(1, 2)`: from two inner vertices to the edge `ab`. -/
theorem rule12_symm {R : Cx K V} {a p q b : V} (hp : R.Free p) (hq : R.Free q) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) {μ : V → ℤ} (h1 : μ p = 1) (h2 : μ q = 2) {k : ℤ}
    (H : (R.inner2 a p q b).Exact (μ) (k)) : (R.addEdge a b).Exact (μ - Pi.single p 1 - Pi.single q 1 - Pi.single q 1) (k - 2) := by
  have hab : ∀ m, R.ann b (R.ann a m) = -R.ann a (R.ann b m) := R.aa b a
  intro z hz dz
  obtain ⟨m, n⟩ := z
  simp only [Submodule.mem_prod] at hz
  obtain ⟨m_m, m_n⟩ := hz
  have e1 : R.d m = 0 := by
    have := congrArg (fun w => w.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have e2 : R.d n = R.ann a (R.ann b m) := by
    have := congrArg (fun w => w.2) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  obtain ⟨w, hw, dw⟩ := H (((((0, 0), (0, 0)), ((0, 0), (0, R.ann b m))), (((0, m), (0, 0)), ((0, 0), (0, 0)))), ((((0, 0), (0, 0)), ((0, -n), (0, 0))), (((0, 0), (0, 0)), ((0, 0), (0, 0))))) (by
    refine ⟨⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, ?_⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, ?_⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩, ⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, ?_⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩⟩
    · exact mem_congr (R.aW b m_m) (by abel) (by ring)
    · wt m_m
    · exact Submodule.neg_mem _ (mem_congr (m_n) (by abel) (by ring))
    ) (by
    first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2]; (repeat' apply And.intro) <;> module))
  obtain ⟨⟨⟨⟨⟨u00000, u00001⟩, ⟨u00010, u00011⟩⟩, ⟨⟨u00100, u00101⟩, ⟨u00110, pq3⟩⟩⟩, ⟨⟨⟨u01000, c2q⟩, ⟨u01010, u01011⟩⟩, ⟨⟨c23, u01101⟩, ⟨u01110, u01111⟩⟩⟩⟩, ⟨⟨⟨⟨u10000, u10001⟩, ⟨u10010, u10011⟩⟩, ⟨⟨u10100, c1q3⟩, ⟨u10110, u10111⟩⟩⟩, ⟨⟨⟨u11000, u11001⟩, ⟨u11010, u11011⟩⟩, ⟨⟨u11100, u11101⟩, ⟨u11110, u11111⟩⟩⟩⟩⟩ := w
  simp only [Submodule.mem_prod] at hw
  obtain ⟨⟨⟨⟨⟨m_u00000, m_u00001⟩, ⟨m_u00010, m_u00011⟩⟩, ⟨⟨m_u00100, m_u00101⟩, ⟨m_u00110, m_pq3⟩⟩⟩, ⟨⟨⟨m_u01000, m_c2q⟩, ⟨m_u01010, m_u01011⟩⟩, ⟨⟨m_c23, m_u01101⟩, ⟨m_u01110, m_u01111⟩⟩⟩⟩, ⟨⟨⟨⟨m_u10000, m_u10001⟩, ⟨m_u10010, m_u10011⟩⟩, ⟨⟨m_u10100, m_c1q3⟩, ⟨m_u10110, m_u10111⟩⟩⟩, ⟨⟨⟨m_u11000, m_u11001⟩, ⟨m_u11010, m_u11011⟩⟩, ⟨⟨m_u11100, m_u11101⟩, ⟨m_u11110, m_u11111⟩⟩⟩⟩⟩ := hw
  obtain rfl : u00000 = 0 := by kill m_u00000
  obtain rfl : u00001 = 0 := by kill m_u00001
  obtain rfl : u00010 = 0 := by kill m_u00010
  obtain rfl : u00011 = 0 := by kill m_u00011
  obtain rfl : u00100 = 0 := by kill m_u00100
  obtain rfl : u00101 = 0 := by kill m_u00101
  obtain rfl : u00110 = 0 := by kill m_u00110
  obtain rfl : u01000 = 0 := by kill m_u01000
  obtain rfl : u01010 = 0 := by kill m_u01010
  obtain rfl : u01011 = 0 := by kill m_u01011
  obtain rfl : u01101 = 0 := by kill m_u01101
  obtain rfl : u01110 = 0 := by kill m_u01110
  obtain rfl : u01111 = 0 := by kill m_u01111
  obtain rfl : u10000 = 0 := by kill m_u10000
  obtain rfl : u10001 = 0 := by kill m_u10001
  obtain rfl : u10010 = 0 := by kill m_u10010
  obtain rfl : u10011 = 0 := by kill m_u10011
  obtain rfl : u10100 = 0 := by kill m_u10100
  obtain rfl : u10110 = 0 := by kill m_u10110
  obtain rfl : u10111 = 0 := by kill m_u10111
  obtain rfl : u11000 = 0 := by kill m_u11000
  obtain rfl : u11001 = 0 := by kill m_u11001
  obtain rfl : u11010 = 0 := by kill m_u11010
  obtain rfl : u11011 = 0 := by kill m_u11011
  obtain rfl : u11100 = 0 := by kill m_u11100
  obtain rfl : u11101 = 0 := by kill m_u11101
  obtain rfl : u11110 = 0 := by kill m_u11110
  obtain rfl : u11111 = 0 := by kill m_u11111
  have g1 : R.d c2q = m := by
    have := congrArg (fun w => w.1.2.1.1.2) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g2 : pq3 = R.d c23 + R.ann b c2q := by
    have := congrArg (fun w => w.1.2.2.1.1) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g3 : R.d c1q3 = n - R.ann a pq3 := by
    have := congrArg (fun w => w.2.1.2.1.2) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  refine ⟨(c2q, -c1q3 + R.ann a c23), ⟨?_, ?_⟩, ?_⟩
  · wt m_c2q
  · exact Submodule.add_mem _ (Submodule.neg_mem _ (mem_congr (m_c1q3) (by abel) (by ring))) (mem_congr (R.aW a m_c23) (by abel) (by ring))
  · first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, g1, g2, g3]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, g1, g2, g3]; (repeat' apply And.intro) <;> module)

/-- Weights `(2, 1)`: from the edge `ab` to two inner vertices. -/
theorem rule21 {R : Cx K V} {a p q b : V} (hp : R.Free p) (hq : R.Free q) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) {μ : V → ℤ} (h1 : μ p = 2) (h2 : μ q = 1) {k : ℤ}
    (H : (R.addEdge a b).Exact (μ - Pi.single p 1 - Pi.single p 1 - Pi.single q 1) (k - 2)) : (R.inner2 a p q b).Exact (μ) (k) := by
  have hab : ∀ m, R.ann b (R.ann a m) = -R.ann a (R.ann b m) := R.aa b a
  intro z hz dz
  obtain ⟨⟨⟨⟨⟨u00000, u00001⟩, ⟨u00010, u00011⟩⟩, ⟨⟨u00100, u00101⟩, ⟨u00110, u00111⟩⟩⟩, ⟨⟨⟨u01000, u01001⟩, ⟨c2p, u01011⟩⟩, ⟨⟨u01100, u01101⟩, ⟨u01110, u01111⟩⟩⟩⟩, ⟨⟨⟨⟨u10000, u10001⟩, ⟨u10010, c1pq⟩⟩, ⟨⟨u10100, u10101⟩, ⟨c1p3, u10111⟩⟩⟩, ⟨⟨⟨c12, u11001⟩, ⟨u11010, u11011⟩⟩, ⟨⟨u11100, u11101⟩, ⟨u11110, u11111⟩⟩⟩⟩⟩ := z
  simp only [Submodule.mem_prod] at hz
  obtain ⟨⟨⟨⟨⟨m_u00000, m_u00001⟩, ⟨m_u00010, m_u00011⟩⟩, ⟨⟨m_u00100, m_u00101⟩, ⟨m_u00110, m_u00111⟩⟩⟩, ⟨⟨⟨m_u01000, m_u01001⟩, ⟨m_c2p, m_u01011⟩⟩, ⟨⟨m_u01100, m_u01101⟩, ⟨m_u01110, m_u01111⟩⟩⟩⟩, ⟨⟨⟨⟨m_u10000, m_u10001⟩, ⟨m_u10010, m_c1pq⟩⟩, ⟨⟨m_u10100, m_u10101⟩, ⟨m_c1p3, m_u10111⟩⟩⟩, ⟨⟨⟨m_c12, m_u11001⟩, ⟨m_u11010, m_u11011⟩⟩, ⟨⟨m_u11100, m_u11101⟩, ⟨m_u11110, m_u11111⟩⟩⟩⟩⟩ := hz
  obtain rfl : u00000 = 0 := by kill m_u00000
  obtain rfl : u00001 = 0 := by kill m_u00001
  obtain rfl : u00010 = 0 := by kill m_u00010
  obtain rfl : u00011 = 0 := by kill m_u00011
  obtain rfl : u00100 = 0 := by kill m_u00100
  obtain rfl : u00101 = 0 := by kill m_u00101
  obtain rfl : u00110 = 0 := by kill m_u00110
  obtain rfl : u00111 = 0 := by kill m_u00111
  obtain rfl : u01000 = 0 := by kill m_u01000
  obtain rfl : u01001 = 0 := by kill m_u01001
  obtain rfl : u01011 = 0 := by kill m_u01011
  obtain rfl : u01100 = 0 := by kill m_u01100
  obtain rfl : u01101 = 0 := by kill m_u01101
  obtain rfl : u01110 = 0 := by kill m_u01110
  obtain rfl : u01111 = 0 := by kill m_u01111
  obtain rfl : u10000 = 0 := by kill m_u10000
  obtain rfl : u10001 = 0 := by kill m_u10001
  obtain rfl : u10010 = 0 := by kill m_u10010
  obtain rfl : u10100 = 0 := by kill m_u10100
  obtain rfl : u10101 = 0 := by kill m_u10101
  obtain rfl : u10111 = 0 := by kill m_u10111
  obtain rfl : u11001 = 0 := by kill m_u11001
  obtain rfl : u11010 = 0 := by kill m_u11010
  obtain rfl : u11011 = 0 := by kill m_u11011
  obtain rfl : u11100 = 0 := by kill m_u11100
  obtain rfl : u11101 = 0 := by kill m_u11101
  obtain rfl : u11110 = 0 := by kill m_u11110
  obtain rfl : u11111 = 0 := by kill m_u11111
  have e0 : c1pq = -R.d c12 - R.ann a c2p := by
    have := congrArg (fun w => w.2.2.1.1.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  subst e0
  have e1 : R.d c2p = 0 := by
    have := congrArg (fun w => w.1.2.1.2.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have e2 : R.d c1p3 = -R.ann b (R.d c12) + R.ann a (R.ann b c2p) := by
    have := congrArg (fun w => w.2.1.2.2.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  obtain ⟨w, hw, dw⟩ := H (c2p, c1p3 - R.ann b c12) (by
    refine ⟨?_, ?_⟩
    · wt m_c2p
    · exact Submodule.sub_mem _ (mem_congr (m_c1p3) (by abel) (by ring)) (mem_congr (R.aW b m_c12) (by abel) (by ring))
    ) (by
    first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2]; (repeat' apply And.intro) <;> module))
  obtain ⟨m, n⟩ := w
  simp only [Submodule.mem_prod] at hw
  obtain ⟨m_m, m_n⟩ := hw
  have g1 : R.d m = c2p := by
    have := congrArg (fun w => w.1) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g2 : R.d n = R.ann a (R.ann b m) - c1p3 + R.ann b c12 := by
    have := congrArg (fun w => w.2) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  refine ⟨(((((0, 0), (0, 0)), ((0, 0), (0, 0))), (((0, 0), (m, 0)), ((0, 0), (0, 0)))), ((((0, 0), (0, c12 - R.ann a m)), ((0, 0), (n, 0))), (((0, 0), (0, 0)), ((0, 0), (0, 0))))), ⟨⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨?_, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩, ⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, ?_⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨?_, Submodule.zero_mem _⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩⟩, ?_⟩
  · wt m_m
  · exact Submodule.sub_mem _ (mem_congr (m_c12) (by abel) (by ring)) (mem_congr (R.aW a m_m) (by abel) (by ring))
  · wt m_n
  · first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, g1, g2]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, g1, g2]; (repeat' apply And.intro) <;> module)

/-- Weights `(2, 1)`: from two inner vertices to the edge `ab`. -/
theorem rule21_symm {R : Cx K V} {a p q b : V} (hp : R.Free p) (hq : R.Free q) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) {μ : V → ℤ} (h1 : μ p = 2) (h2 : μ q = 1) {k : ℤ}
    (H : (R.inner2 a p q b).Exact (μ) (k)) : (R.addEdge a b).Exact (μ - Pi.single p 1 - Pi.single p 1 - Pi.single q 1) (k - 2) := by
  have hab : ∀ m, R.ann b (R.ann a m) = -R.ann a (R.ann b m) := R.aa b a
  intro z hz dz
  obtain ⟨m, n⟩ := z
  simp only [Submodule.mem_prod] at hz
  obtain ⟨m_m, m_n⟩ := hz
  have e1 : R.d m = 0 := by
    have := congrArg (fun w => w.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have e2 : R.d n = R.ann a (R.ann b m) := by
    have := congrArg (fun w => w.2) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  obtain ⟨w, hw, dw⟩ := H (((((0, 0), (0, 0)), ((0, 0), (0, 0))), (((0, 0), (m, 0)), ((0, 0), (0, 0)))), ((((0, 0), (0, -R.ann a m)), ((0, 0), (n, 0))), (((0, 0), (0, 0)), ((0, 0), (0, 0))))) (by
    refine ⟨⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨?_, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩, ⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, ?_⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨?_, Submodule.zero_mem _⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩⟩
    · wt m_m
    · exact Submodule.neg_mem _ (mem_congr (R.aW a m_m) (by abel) (by ring))
    · wt m_n
    ) (by
    first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2]; (repeat' apply And.intro) <;> module))
  obtain ⟨⟨⟨⟨⟨u00000, u00001⟩, ⟨u00010, u00011⟩⟩, ⟨⟨u00100, u00101⟩, ⟨u00110, u00111⟩⟩⟩, ⟨⟨⟨u01000, u01001⟩, ⟨c2p, u01011⟩⟩, ⟨⟨u01100, u01101⟩, ⟨u01110, u01111⟩⟩⟩⟩, ⟨⟨⟨⟨u10000, u10001⟩, ⟨u10010, c1pq⟩⟩, ⟨⟨u10100, u10101⟩, ⟨c1p3, u10111⟩⟩⟩, ⟨⟨⟨c12, u11001⟩, ⟨u11010, u11011⟩⟩, ⟨⟨u11100, u11101⟩, ⟨u11110, u11111⟩⟩⟩⟩⟩ := w
  simp only [Submodule.mem_prod] at hw
  obtain ⟨⟨⟨⟨⟨m_u00000, m_u00001⟩, ⟨m_u00010, m_u00011⟩⟩, ⟨⟨m_u00100, m_u00101⟩, ⟨m_u00110, m_u00111⟩⟩⟩, ⟨⟨⟨m_u01000, m_u01001⟩, ⟨m_c2p, m_u01011⟩⟩, ⟨⟨m_u01100, m_u01101⟩, ⟨m_u01110, m_u01111⟩⟩⟩⟩, ⟨⟨⟨⟨m_u10000, m_u10001⟩, ⟨m_u10010, m_c1pq⟩⟩, ⟨⟨m_u10100, m_u10101⟩, ⟨m_c1p3, m_u10111⟩⟩⟩, ⟨⟨⟨m_c12, m_u11001⟩, ⟨m_u11010, m_u11011⟩⟩, ⟨⟨m_u11100, m_u11101⟩, ⟨m_u11110, m_u11111⟩⟩⟩⟩⟩ := hw
  obtain rfl : u00000 = 0 := by kill m_u00000
  obtain rfl : u00001 = 0 := by kill m_u00001
  obtain rfl : u00010 = 0 := by kill m_u00010
  obtain rfl : u00011 = 0 := by kill m_u00011
  obtain rfl : u00100 = 0 := by kill m_u00100
  obtain rfl : u00101 = 0 := by kill m_u00101
  obtain rfl : u00110 = 0 := by kill m_u00110
  obtain rfl : u00111 = 0 := by kill m_u00111
  obtain rfl : u01000 = 0 := by kill m_u01000
  obtain rfl : u01001 = 0 := by kill m_u01001
  obtain rfl : u01011 = 0 := by kill m_u01011
  obtain rfl : u01100 = 0 := by kill m_u01100
  obtain rfl : u01101 = 0 := by kill m_u01101
  obtain rfl : u01110 = 0 := by kill m_u01110
  obtain rfl : u01111 = 0 := by kill m_u01111
  obtain rfl : u10000 = 0 := by kill m_u10000
  obtain rfl : u10001 = 0 := by kill m_u10001
  obtain rfl : u10010 = 0 := by kill m_u10010
  obtain rfl : u10100 = 0 := by kill m_u10100
  obtain rfl : u10101 = 0 := by kill m_u10101
  obtain rfl : u10111 = 0 := by kill m_u10111
  obtain rfl : u11001 = 0 := by kill m_u11001
  obtain rfl : u11010 = 0 := by kill m_u11010
  obtain rfl : u11011 = 0 := by kill m_u11011
  obtain rfl : u11100 = 0 := by kill m_u11100
  obtain rfl : u11101 = 0 := by kill m_u11101
  obtain rfl : u11110 = 0 := by kill m_u11110
  obtain rfl : u11111 = 0 := by kill m_u11111
  have g1 : R.d c2p = m := by
    have := congrArg (fun w => w.1.2.1.2.1) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g2 : c1pq = -R.d c12 - R.ann a c2p := by
    have := congrArg (fun w => w.2.2.1.1.1) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g3 : R.d c1p3 = R.ann b c1pq - n := by
    have := congrArg (fun w => w.2.1.2.2.1) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  refine ⟨(c2p, c1p3 - R.ann b c12), ⟨?_, ?_⟩, ?_⟩
  · wt m_c2p
  · exact Submodule.sub_mem _ (mem_congr (m_c1p3) (by abel) (by ring)) (mem_congr (R.aW b m_c12) (by abel) (by ring))
  · first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, g1, g2, g3]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, g1, g2, g3]; (repeat' apply And.intro) <;> module)

/-- Weights `(2, 2)`: from one inner vertex of weight `1` to two inner vertices. -/
theorem rule22 {R : Cx K V} {a p q b : V} (hp : R.Free p) (hq : R.Free q) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) {μ : V → ℤ} (h1 : μ p = 2) (h2 : μ q = 2) {k : ℤ}
    (H : (R.inner1 a p b).Exact (μ - Pi.single p 1 - Pi.single q 1 - Pi.single q 1) (k - 2)) : (R.inner2 a p q b).Exact (μ) (k) := by
  have hab : ∀ m, R.ann b (R.ann a m) = -R.ann a (R.ann b m) := R.aa b a
  intro z hz dz
  obtain ⟨⟨⟨⟨⟨u00000, u00001⟩, ⟨u00010, u00011⟩⟩, ⟨⟨u00100, u00101⟩, ⟨u00110, u00111⟩⟩⟩, ⟨⟨⟨u01000, u01001⟩, ⟨u01010, c2pq⟩⟩, ⟨⟨u01100, u01101⟩, ⟨c2p3, u01111⟩⟩⟩⟩, ⟨⟨⟨⟨u10000, u10001⟩, ⟨u10010, u10011⟩⟩, ⟨⟨u10100, u10101⟩, ⟨u10110, c1pq3⟩⟩⟩, ⟨⟨⟨u11000, c12q⟩, ⟨u11010, u11011⟩⟩, ⟨⟨c123, u11101⟩, ⟨u11110, u11111⟩⟩⟩⟩⟩ := z
  simp only [Submodule.mem_prod] at hz
  obtain ⟨⟨⟨⟨⟨m_u00000, m_u00001⟩, ⟨m_u00010, m_u00011⟩⟩, ⟨⟨m_u00100, m_u00101⟩, ⟨m_u00110, m_u00111⟩⟩⟩, ⟨⟨⟨m_u01000, m_u01001⟩, ⟨m_u01010, m_c2pq⟩⟩, ⟨⟨m_u01100, m_u01101⟩, ⟨m_c2p3, m_u01111⟩⟩⟩⟩, ⟨⟨⟨⟨m_u10000, m_u10001⟩, ⟨m_u10010, m_u10011⟩⟩, ⟨⟨m_u10100, m_u10101⟩, ⟨m_u10110, m_c1pq3⟩⟩⟩, ⟨⟨⟨m_u11000, m_c12q⟩, ⟨m_u11010, m_u11011⟩⟩, ⟨⟨m_c123, m_u11101⟩, ⟨m_u11110, m_u11111⟩⟩⟩⟩⟩ := hz
  obtain rfl : u00000 = 0 := by kill m_u00000
  obtain rfl : u00001 = 0 := by kill m_u00001
  obtain rfl : u00010 = 0 := by kill m_u00010
  obtain rfl : u00011 = 0 := by kill m_u00011
  obtain rfl : u00100 = 0 := by kill m_u00100
  obtain rfl : u00101 = 0 := by kill m_u00101
  obtain rfl : u00110 = 0 := by kill m_u00110
  obtain rfl : u00111 = 0 := by kill m_u00111
  obtain rfl : u01000 = 0 := by kill m_u01000
  obtain rfl : u01001 = 0 := by kill m_u01001
  obtain rfl : u01010 = 0 := by kill m_u01010
  obtain rfl : u01100 = 0 := by kill m_u01100
  obtain rfl : u01101 = 0 := by kill m_u01101
  obtain rfl : u01111 = 0 := by kill m_u01111
  obtain rfl : u10000 = 0 := by kill m_u10000
  obtain rfl : u10001 = 0 := by kill m_u10001
  obtain rfl : u10010 = 0 := by kill m_u10010
  obtain rfl : u10011 = 0 := by kill m_u10011
  obtain rfl : u10100 = 0 := by kill m_u10100
  obtain rfl : u10101 = 0 := by kill m_u10101
  obtain rfl : u10110 = 0 := by kill m_u10110
  obtain rfl : u11000 = 0 := by kill m_u11000
  obtain rfl : u11010 = 0 := by kill m_u11010
  obtain rfl : u11011 = 0 := by kill m_u11011
  obtain rfl : u11101 = 0 := by kill m_u11101
  obtain rfl : u11110 = 0 := by kill m_u11110
  obtain rfl : u11111 = 0 := by kill m_u11111
  have e0 : c1pq3 = R.d c123 + R.ann b c12q - R.ann a c2p3 := by
    have := congrArg (fun w => w.2.2.2.1.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  subst e0
  have e1 : R.d c2pq = 0 := by
    have := congrArg (fun w => w.1.2.1.2.2) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have e2 : R.d c2p3 = R.ann b c2pq := by
    have := congrArg (fun w => w.1.2.2.2.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have e3 : R.d c12q = -R.ann a c2pq := by
    have := congrArg (fun w => w.2.2.1.1.2) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  obtain ⟨w, hw, dw⟩ := H (((0, c2pq), (-c2p3, 0)), ((-c12q, 0), (0, 0))) (by
    refine ⟨⟨⟨Submodule.zero_mem _, ?_⟩, ⟨?_, Submodule.zero_mem _⟩⟩, ⟨⟨?_, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩
    · wt m_c2pq
    · exact Submodule.neg_mem _ (mem_congr (m_c2p3) (by abel) (by ring))
    · exact Submodule.neg_mem _ (mem_congr (m_c12q) (by abel) (by ring))
    ) (by
    first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3]; (repeat' apply And.intro) <;> module))
  obtain ⟨⟨⟨u000, x⟩, ⟨y3, u011⟩⟩, ⟨⟨y1, u101⟩, ⟨u110, u111⟩⟩⟩ := w
  simp only [Submodule.mem_prod] at hw
  obtain ⟨⟨⟨m_u000, m_x⟩, ⟨m_y3, m_u011⟩⟩, ⟨⟨m_y1, m_u101⟩, ⟨m_u110, m_u111⟩⟩⟩ := hw
  obtain rfl : u000 = 0 := by kill m_u000
  obtain rfl : u011 = 0 := by kill m_u011
  obtain rfl : u101 = 0 := by kill m_u101
  obtain rfl : u110 = 0 := by kill m_u110
  obtain rfl : u111 = 0 := by kill m_u111
  have g1 : R.d x = -c2pq := by
    have := congrArg (fun w => w.1.1.2) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g2 : R.d y1 = R.ann a x + c12q := by
    have := congrArg (fun w => w.2.1.1) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g3 : R.d y3 = -R.ann b x + c2p3 := by
    have := congrArg (fun w => w.1.2.1) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  refine ⟨(((((0, 0), (0, 0)), ((0, 0), (0, 0))), (((0, 0), (0, x)), ((0, 0), (-y3, 0)))), ((((0, 0), (0, 0)), ((0, 0), (0, R.ann a y3 - R.ann b y1 + c123))), (((0, -y1), (0, 0)), ((0, 0), (0, 0))))), ⟨⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, ?_⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨?_, Submodule.zero_mem _⟩⟩⟩⟩, ⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, ?_⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, ?_⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩⟩, ?_⟩
  · wt m_x
  · exact Submodule.neg_mem _ (mem_congr (m_y3) (by abel) (by ring))
  · exact Submodule.add_mem _ (Submodule.sub_mem _ (mem_congr (R.aW a m_y3) (by abel) (by ring)) (mem_congr (R.aW b m_y1) (by abel) (by ring))) (mem_congr (m_c123) (by abel) (by ring))
  · exact Submodule.neg_mem _ (mem_congr (m_y1) (by abel) (by ring))
  · first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3, g1, g2, g3]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3, g1, g2, g3]; (repeat' apply And.intro) <;> module)

/-- Weights `(2, 2)`: from two inner vertices to one inner vertex of weight `1`. -/
theorem rule22_symm {R : Cx K V} {a p q b : V} (hp : R.Free p) (hq : R.Free q) (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) {μ : V → ℤ} (h1 : μ p = 2) (h2 : μ q = 2) {k : ℤ}
    (H : (R.inner2 a p q b).Exact (μ) (k)) : (R.inner1 a p b).Exact (μ - Pi.single p 1 - Pi.single q 1 - Pi.single q 1) (k - 2) := by
  have hab : ∀ m, R.ann b (R.ann a m) = -R.ann a (R.ann b m) := R.aa b a
  intro z hz dz
  obtain ⟨⟨⟨u000, x⟩, ⟨y3, u011⟩⟩, ⟨⟨y1, u101⟩, ⟨u110, u111⟩⟩⟩ := z
  simp only [Submodule.mem_prod] at hz
  obtain ⟨⟨⟨m_u000, m_x⟩, ⟨m_y3, m_u011⟩⟩, ⟨⟨m_y1, m_u101⟩, ⟨m_u110, m_u111⟩⟩⟩ := hz
  obtain rfl : u000 = 0 := by kill m_u000
  obtain rfl : u011 = 0 := by kill m_u011
  obtain rfl : u101 = 0 := by kill m_u101
  obtain rfl : u110 = 0 := by kill m_u110
  obtain rfl : u111 = 0 := by kill m_u111
  have e1 : R.d x = 0 := by
    have := congrArg (fun w => w.1.1.2) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have e2 : R.d y1 = R.ann a x := by
    have := congrArg (fun w => w.2.1.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have e3 : R.d y3 = -R.ann b x := by
    have := congrArg (fun w => w.1.2.1) dz
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  obtain ⟨w, hw, dw⟩ := H (((((0, 0), (0, 0)), ((0, 0), (0, 0))), (((0, 0), (0, x)), ((0, 0), (-y3, 0)))), ((((0, 0), (0, 0)), ((0, 0), (0, R.ann a y3 - R.ann b y1))), (((0, -y1), (0, 0)), ((0, 0), (0, 0))))) (by
    refine ⟨⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, ?_⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨?_, Submodule.zero_mem _⟩⟩⟩⟩, ⟨⟨⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, ?_⟩⟩⟩, ⟨⟨⟨Submodule.zero_mem _, ?_⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩, ⟨⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩⟩⟩
    · wt m_x
    · exact Submodule.neg_mem _ (mem_congr (m_y3) (by abel) (by ring))
    · exact Submodule.sub_mem _ (mem_congr (R.aW a m_y3) (by abel) (by ring)) (mem_congr (R.aW b m_y1) (by abel) (by ring))
    · exact Submodule.neg_mem _ (mem_congr (m_y1) (by abel) (by ring))
    ) (by
    first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3]; (repeat' apply And.intro) <;> module))
  obtain ⟨⟨⟨⟨⟨u00000, u00001⟩, ⟨u00010, u00011⟩⟩, ⟨⟨u00100, u00101⟩, ⟨u00110, u00111⟩⟩⟩, ⟨⟨⟨u01000, u01001⟩, ⟨u01010, c2pq⟩⟩, ⟨⟨u01100, u01101⟩, ⟨c2p3, u01111⟩⟩⟩⟩, ⟨⟨⟨⟨u10000, u10001⟩, ⟨u10010, u10011⟩⟩, ⟨⟨u10100, u10101⟩, ⟨u10110, c1pq3⟩⟩⟩, ⟨⟨⟨u11000, c12q⟩, ⟨u11010, u11011⟩⟩, ⟨⟨c123, u11101⟩, ⟨u11110, u11111⟩⟩⟩⟩⟩ := w
  simp only [Submodule.mem_prod] at hw
  obtain ⟨⟨⟨⟨⟨m_u00000, m_u00001⟩, ⟨m_u00010, m_u00011⟩⟩, ⟨⟨m_u00100, m_u00101⟩, ⟨m_u00110, m_u00111⟩⟩⟩, ⟨⟨⟨m_u01000, m_u01001⟩, ⟨m_u01010, m_c2pq⟩⟩, ⟨⟨m_u01100, m_u01101⟩, ⟨m_c2p3, m_u01111⟩⟩⟩⟩, ⟨⟨⟨⟨m_u10000, m_u10001⟩, ⟨m_u10010, m_u10011⟩⟩, ⟨⟨m_u10100, m_u10101⟩, ⟨m_u10110, m_c1pq3⟩⟩⟩, ⟨⟨⟨m_u11000, m_c12q⟩, ⟨m_u11010, m_u11011⟩⟩, ⟨⟨m_c123, m_u11101⟩, ⟨m_u11110, m_u11111⟩⟩⟩⟩⟩ := hw
  obtain rfl : u00000 = 0 := by kill m_u00000
  obtain rfl : u00001 = 0 := by kill m_u00001
  obtain rfl : u00010 = 0 := by kill m_u00010
  obtain rfl : u00011 = 0 := by kill m_u00011
  obtain rfl : u00100 = 0 := by kill m_u00100
  obtain rfl : u00101 = 0 := by kill m_u00101
  obtain rfl : u00110 = 0 := by kill m_u00110
  obtain rfl : u00111 = 0 := by kill m_u00111
  obtain rfl : u01000 = 0 := by kill m_u01000
  obtain rfl : u01001 = 0 := by kill m_u01001
  obtain rfl : u01010 = 0 := by kill m_u01010
  obtain rfl : u01100 = 0 := by kill m_u01100
  obtain rfl : u01101 = 0 := by kill m_u01101
  obtain rfl : u01111 = 0 := by kill m_u01111
  obtain rfl : u10000 = 0 := by kill m_u10000
  obtain rfl : u10001 = 0 := by kill m_u10001
  obtain rfl : u10010 = 0 := by kill m_u10010
  obtain rfl : u10011 = 0 := by kill m_u10011
  obtain rfl : u10100 = 0 := by kill m_u10100
  obtain rfl : u10101 = 0 := by kill m_u10101
  obtain rfl : u10110 = 0 := by kill m_u10110
  obtain rfl : u11000 = 0 := by kill m_u11000
  obtain rfl : u11010 = 0 := by kill m_u11010
  obtain rfl : u11011 = 0 := by kill m_u11011
  obtain rfl : u11101 = 0 := by kill m_u11101
  obtain rfl : u11110 = 0 := by kill m_u11110
  obtain rfl : u11111 = 0 := by kill m_u11111
  have g1 : R.d c2pq = -x := by
    have := congrArg (fun w => w.1.2.1.2.2) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g2 : R.d c2p3 = R.ann b c2pq + y3 := by
    have := congrArg (fun w => w.1.2.2.2.1) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  have g3 : R.d c12q = y1 - R.ann a c2pq := by
    have := congrArg (fun w => w.2.2.1.1.2) dw
    simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab] at this
    first | exact this | exact this.symm | linear_combination (norm := module) this | linear_combination (norm := module) -this
  refine ⟨(((0, c2pq), (-c2p3, 0)), ((-c12q, 0), (0, 0))), ⟨⟨⟨Submodule.zero_mem _, ?_⟩, ⟨?_, Submodule.zero_mem _⟩⟩, ⟨⟨?_, Submodule.zero_mem _⟩, ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩⟩, ?_⟩
  · wt m_c2pq
  · exact Submodule.neg_mem _ (mem_congr (m_c2p3) (by abel) (by ring))
  · exact Submodule.neg_mem _ (mem_congr (m_c12q) (by abel) (by ring))
  · first | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3, g1, g2, g3]; done) | (simp [hpq, hpq.symm, hap, hap.symm, haq, haq.symm, hbp, hbp.symm, hbq, hbq.symm, hp.ann0, hq.ann0, R.da, R.dd, R.a2, hab, e1, e2, e3, g1, g2, g3]; (repeat' apply And.intro) <;> module)

end Cx
end Granular
