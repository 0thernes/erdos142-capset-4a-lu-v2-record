import FiniteProjection
import MomentTower

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators

namespace LocalMomentClosure

/-- Actual logarithmic expectation inequality for any normalized finite
private-variable law. x=1-D lies in (0,1], and D=1-x is the packet
discount. No premise asserting a precomputed Jensen gap. -/
theorem finite_discount_tower {ι : Type*} [Fintype ι]
    (p x : ι → ℝ) (g : ℝ)
    (hp : ∑ i,p i=1) (hpn : ∀ i,0 ≤ p i)
    (hx : ∀ i,0 < x i) (hx1 : ∀ i,x i ≤ 1) (hg : 0 < g) (hg1 : g ≤ 1) :
    g * FiniteProjection.av p (fun i => -Real.log (x i)) +
      g^2*(FiniteProjection.var p x/2+
      FiniteProjection.var p (fun i => (Real.sqrt (1-x i))^3)/3+
      FiniteProjection.var p (fun i => (1-x i)^2)/4)
      ≤ Real.log (FiniteProjection.av p (fun i => (x i)^(-g))) := by
  let m := FiniteProjection.av p (fun i => (x i)^(-g))
  let a := m^(-1/g)
  have h := FiniteProjection.normalized_KL_gap p x g hg hp hpn hx hx1
  change 0 < a ∧ a ≤ 1 ∧
    FiniteProjection.av p (fun i => (a/x i)^g-1-Real.log ((a/x i)^g)) =
      Real.log m+g*FiniteProjection.av p (fun i => Real.log (x i)) at h
  have ht := CubicJensen.av_tower_gap p x hp hpn hx hx1 a g h.1 h.2.1 hg.le hg1
  change g^2*(FiniteProjection.var p x/2+
      FiniteProjection.var p (fun i => (Real.sqrt (1-x i))^3)/3+
      FiniteProjection.var p (fun i => (1-x i)^2)/4) ≤
    FiniteProjection.av p (fun i => (a/x i)^g-1-Real.log ((a/x i)^g)) at ht
  rw [h.2.2] at ht
  have hneg : FiniteProjection.av p (fun i => -Real.log (x i)) =
      -FiniteProjection.av p (fun i => Real.log (x i)) := by
    simpa only [neg_one_mul] using
      (FiniteProjection.scale p (fun i => Real.log (x i)) (-1))
  rw [hneg]
  change g*(-FiniteProjection.av p (fun i => Real.log (x i)))+_ ≤ Real.log m
  linarith

#print axioms finite_discount_tower

end LocalMomentClosure
