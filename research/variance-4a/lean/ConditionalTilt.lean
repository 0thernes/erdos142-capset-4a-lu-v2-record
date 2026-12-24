import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators

namespace ConditionalTilt

/-- Finite normalization of the unadjusted tilted sign law.
Each nominal packet sign distribution may have a different finite type. -/
theorem normalized_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i,Fintype (β i)]
    (p W : ∀ i, β i → ℝ)
    (h : ∀ i, (∑ x, p i x*W i x) ≠ 0) :
    (∑ ω : ∀ i,β i, ∏ i, p i (ω i)*W i (ω i)/(∑ x, p i x*W i x)) = 1 := by
  rw [← Fintype.prod_sum (fun i x => p i x*W i x/(∑ a,p i a*W i a))]
  apply Finset.prod_eq_one
  intro i _
  simp only [div_eq_mul_inv,← Finset.sum_mul, mul_inv_cancel₀ (h i)]

/-- Unadjusted tilt identity works even when the adjusted factor f depends
on every sign/other shared coordinate jointly. No independence of f needed. -/
theorem tilt_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i,Fintype (β i)]
    (p W : ∀ i,β i → ℝ) (f : (∀ i,β i) → ℝ)
    (h : ∀ i, (∑ x, p i x*W i x) ≠ 0) :
    (∑ ω : ∀ i, β i, (∏ i, p i (ω i)*W i (ω i))*f ω) =
      (∏ i,∑ x,p i x*W i x) *
      ∑ ω : ∀ i,β i,(∏ i, p i (ω i)*W i (ω i)/(∑ x,p i x*W i x))*f ω := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  field_simp [h i]

/-- Conditional independence of disjoint private-variable groups:
after fixing y, each factor depends only on its private group. This is a
factorization of a finite product distribution, not an assumption about the
original globally adjusted packets. -/
theorem conditional_factorization {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {β : ι → Type*} [∀ i,Fintype (β i)]
    (p : κ → ℝ) (w f : κ → ∀ i,β i → ℝ) :
    (∑ y,p y * ∑ ω : ∀ i,β i, ∏ i,w y i (ω i)*f y i (ω i)) =
      ∑ y,p y * ∏ i,∑ x,w y i x*f y i x := by
  apply Finset.sum_congr rfl
  intro y _
  rw [Fintype.prod_sum]

/-- Jensen step over remaining shared variables. This is the precise lower
bound used after disjoint private factors have been integrated. -/
theorem shared_jensen {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : κ → ℝ) (A : ι → κ → ℝ)
    (hp : ∑ y,p y=1) (hpn : ∀ y,0 ≤ p y) (hA : ∀ i y,0 < A i y) :
    Real.exp (∑ i,∑ y,p y*Real.log (A i y)) ≤
      ∑ y,p y*(∏ i,A i y) := by
  have h := convexOn_exp.map_sum_le (t:=Finset.univ)
    (fun y _ => hpn y) hp (fun y _ => Set.mem_univ (∑ i,Real.log (A i y)))
  rw [Finset.sum_comm]
  have he : ∀ y, Real.exp (∑ i,Real.log (A i y)) = ∏ i,A i y := by
    intro y
    rw [Real.exp_sum]
    simp only [Real.exp_log (hA _ _)]
  simpa only [he,smul_eq_mul,Finset.mul_sum] using h

#print axioms normalized_product
#print axioms tilt_identity
#print axioms conditional_factorization
#print axioms shared_jensen

end ConditionalTilt
