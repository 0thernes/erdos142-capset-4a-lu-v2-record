/- SPDX-License-Identifier: Apache-2.0. AI-assisted verification, 24 December 2026. -/
import Std
set_option autoImplicit false
set_option warningAsError true
namespace MomentTangent

/-- Discrete monomial tangent inequality, homogeneous form.
After clearing denominators this proves the monomial part of every
convex-tangent polynomial certificate for nonnegative rational inputs. -/
theorem monomial_tangent (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : Nat) :
    0 ≤ a^(m+1) + (m : Int)*b^(m+1) - ((m+1 : Nat) : Int)*a*b^m := by
  induction m with
  | zero => simp [Int.pow_succ]
  | succ m ih =>
    have hp : 0 ≤ b^m := Int.pow_nonneg hb
    have hq : 0 ≤ (a-b)*(a-b) := by
      rcases Int.le_total 0 (a-b) with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    have hm : 0 ≤ ((m+1 : Nat) : Int) := Int.natCast_nonneg _
    have h1 := Int.mul_nonneg ha ih
    have h2 := Int.mul_nonneg (Int.mul_nonneg hm hp) hq
    simp only [Int.natCast_succ, Int.pow_succ] at *
    grind

/-- Sum the homogeneous tangent gaps against any nonnegative integer weights.
For rational x,y with common denominator d>0, clearing by d^degree and the
coefficient denominators gives precisely such weights. -/
def weightedGap (a b : Int) (c : Nat → Int) : Nat → Int
  | 0 => 0
  | m+1 => weightedGap a b c m + c m *
    (a^(m+1) + (m : Int)*b^(m+1) - ((m+1 : Nat) : Int)*a*b^m)

theorem weighted_tangent (a b : Int) (c : Nat → Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ m, 0 ≤ c m) (d : Nat) :
    0 ≤ weightedGap a b c d := by
  induction d with
  | zero => simp [weightedGap]
  | succ m ih =>
    exact Int.add_nonneg ih (Int.mul_nonneg (hc m) (monomial_tangent a b ha hb m))

/-- The nonnegative coefficient hypothesis matters. -/
theorem negative_coefficient_control :
    weightedGap 3 1 (fun m => if m = 1 then -1 else 0) 2 < 0 := by decide


end MomentTangent
