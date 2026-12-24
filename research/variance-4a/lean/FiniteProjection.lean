import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open scoped BigOperators

namespace FiniteProjection

noncomputable def av {ι : Type*} [Fintype ι] (p z : ι → ℝ) : ℝ :=
  ∑ i, p i * z i

theorem add {ι : Type*} [Fintype ι] (p x y : ι → ℝ) :
    av p (fun i => x i+y i) = av p x+av p y := by
  unfold av
  simp only [mul_add,Finset.sum_add_distrib]

theorem sub {ι : Type*} [Fintype ι] (p x y : ι → ℝ) :
    av p (fun i => x i-y i) = av p x-av p y := by
  unfold av
  simp only [mul_sub,Finset.sum_sub_distrib]

theorem scale {ι : Type*} [Fintype ι] (p z : ι → ℝ) (a : ℝ) :
    av p (fun i => a*z i) = a*av p z := by
  unfold av
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem constant {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∑ i,p i=1) (c : ℝ) : av p (fun _ => c) = c := by
  unfold av
  rw [← Finset.sum_mul,hp,one_mul]

theorem nonnegative {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i,0 ≤ p i) (z : ι → ℝ) (hz : ∀ i,0 ≤ z i) :
    0 ≤ av p z := by
  unfold av
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hz i))

theorem swap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (z : ι → κ → ℝ) :
    av p (fun i => av q (z i)) = av q (fun j => av p (fun i => z i j)) := by
  unfold av
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

noncomputable def av2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (z : ι → κ → ℝ) : ℝ :=
  av p (fun i => av q (z i))

theorem add2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (z w : ι → κ → ℝ) :
    av2 p q (fun i j => z i j+w i j) = av2 p q z+av2 p q w := by
  unfold av2
  simp only [add]

theorem scale2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (z : ι → κ → ℝ) (a : ℝ) :
    av2 p q (fun i j => a*z i j) = a*av2 p q z := by
  unfold av2
  simp only [scale]

theorem separable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    av2 p q (fun i j => u i*v j) = av p u*av q v := by
  unfold av2
  simp only [scale]
  simp_rw [mul_comm _ (av q v)]
  rw [scale,mul_comm]

/-- Exact finite product-measure variance decomposition. Both conditional
mean projections are orthogonal and the residual has nonnegative variance. -/
theorem anova_identity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (z : ι → κ → ℝ)
    (hp : ∑ i,p i=1) (hq : ∑ j,q j=1) :
    let u := fun i => av q (z i)
    let v := fun j => av p (fun i => z i j)
    let m := av p u
    av2 p q (fun i j => (z i j-m)^2) =
      av p (fun i => (u i-m)^2) + av q (fun j => (v j-m)^2) +
      av2 p q (fun i j => (z i j-u i-v j+m)^2) := by
  dsimp only
  let u := fun i => av q (z i)
  let v := fun j => av p (fun i => z i j)
  let m := av p u
  let U := fun i => u i-m
  let V := fun j => v j-m
  let R := fun i j => z i j-u i-v j+m
  have hm : av q v = m := (swap p q z).symm
  have hU : av p U = 0 := by
    dsimp [U]
    rw [sub,constant p hp]
    change m-m=0
    exact sub_self _
  have hV : av q V = 0 := by
    dsimp [V]
    rw [sub,constant q hq,hm,sub_self]
  have hRow (i : ι) : av q (R i)=0 := by
    dsimp [R]
    rw [add,sub,sub,constant q hq,constant q hq,hm]
    change u i-u i-m+m=0
    ring
  have hCol (j : κ) : av p (fun i => R i j)=0 := by
    dsimp [R]
    rw [add,sub,sub,constant p hp,constant p hp]
    change v j-m-v j+m=0
    ring
  have hUR : av2 p q (fun i j => U i*R i j)=0 := by
    unfold av2
    simp only [scale,hRow,mul_zero]
    exact constant p hp 0
  have hVR : av2 p q (fun i j => V j*R i j)=0 := by
    unfold av2
    rw [swap]
    simp only [scale,hCol,mul_zero]
    exact constant q hq 0
  have hUV : av2 p q (fun i j => U i*V j)=0 := by
    rw [separable,hU,hV,mul_zero]
  have hU2 : av2 p q (fun i _ => (U i)^2) = av p (fun i => (U i)^2) := by
    unfold av2
    simp only [constant q hq]
  have hV2 : av2 p q (fun _ j => (V j)^2) = av q (fun j => (V j)^2) := by
    unfold av2
    exact constant p hp _
  change av2 p q (fun i j => (z i j-m)^2)=
    av p (fun i => (U i)^2)+av q (fun j => (V j)^2)+av2 p q (fun i j => (R i j)^2)
  have heq : ∀ i j, (z i j-m)^2 =
      (U i)^2+(V j)^2+(R i j)^2 + 2*(U i*V j)+2*(U i*R i j)+2*(V j*R i j) := by
    intro i j
    dsimp [U,V,R]
    ring
  simp only [heq,add2,scale2,hU2,hV2,hUV,hUR,hVR,mul_zero,add_zero]

theorem anova_lower {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (z : ι → κ → ℝ)
    (hp : ∑ i,p i=1) (hq : ∑ j,q j=1)
    (hpn : ∀ i,0 ≤ p i) (hqn : ∀ j,0 ≤ q j) :
    let u := fun i => av q (z i)
    let v := fun j => av p (fun i => z i j)
    let m := av p u
    av p (fun i => (u i-m)^2) + av q (fun j => (v j-m)^2) ≤
      av2 p q (fun i j => (z i j-m)^2) := by
  dsimp only
  rw [anova_identity p q z hp hq]
  apply le_add_of_nonneg_right
  apply nonnegative p hpn
  intro i
  exact nonnegative q hqn _ (fun j => sq_nonneg _)

#print axioms separable
#print axioms anova_identity
#print axioms anova_lower



noncomputable def var {ι : Type*} [Fintype ι] (p z : ι → ℝ) : ℝ :=
  av p (fun i => (z i-av p z)^2)

theorem center {ι : Type*} [Fintype ι] (p z : ι → ℝ)
    (hp : ∑ i,p i=1) (c : ℝ) :
    av p (fun i => (z i-c)^2)=var p z+(av p z-c)^2 := by
  have expand (a : ℝ) : av p (fun i => (z i-a)^2)=av p (fun i => (z i)^2)-2*a*av p z+a^2 := by
    have he : ∀ i, (z i-a)^2 = (z i)^2-(2*a)*z i+a^2 := by intro i; ring
    simp only [he,add,sub,scale,constant p hp]
  rw [expand,var,expand]
  ring

theorem total_variance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (z : ι → κ → ℝ)
    (hq : ∑ j,q j=1) :
    let u := fun i => av q (z i)
    let m := av p u
    av2 p q (fun i j => (z i j-m)^2)=
      av p (fun i => var q (z i))+av p (fun i => (u i-m)^2) := by
  dsimp only
  unfold av2
  simp only [center q _ hq,add]

/-- Convexity of variance over averaging a second independent coordinate.
This justifies discarding shared coefficients before the sign covariance
channel, in the direction of a lower bound. -/
theorem variance_mixture_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (z : ι → κ → ℝ)
    (hp : ∑ i,p i=1) (hq : ∑ j,q j=1)
    (hpn : ∀ i,0 ≤ p i) (hqn : ∀ j,0 ≤ q j) :
    var q (fun j => av p (fun i => z i j)) ≤
      av p (fun i => var q (z i)) := by
  have h := anova_lower p q z hp hq hpn hqn
  dsimp only at h
  rw [total_variance p q z hq] at h
  unfold var
  rw [← swap p q z]
  change _ ≤ av p (fun i => var q (z i))
  exact le_of_add_le_add_left (h.trans_eq (add_comm _ _))

/-- Pairwise variance identity, used to reduce the cubic or quartic channel
to two independent private replicas given the shared variables. -/
theorem pairwise_var {ι : Type*} [Fintype ι] (p z : ι → ℝ)
    (hp : ∑ i,p i=1) :
    av2 p p (fun i j => (z i-z j)^2) = 2*var p z := by
  have ha : ∀ i j, (z i-z j)^2 = (z i)^2+(z j)^2+(-2)*(z i*z j) := by
    intro i j; ring
  have h1 : av2 p p (fun i _ => (z i)^2)=av p (fun i => (z i)^2) := by
    unfold av2
    simp only [constant p hp]
  have h2 : av2 p p (fun _ j => (z j)^2)=av p (fun j => (z j)^2) := by
    unfold av2
    exact constant p hp _
  have h3 : var p z = av p (fun i => (z i)^2)-(av p z)^2 := by
    have h := center p z hp 0
    simp only [sub_zero] at h
    linarith
  simp only [ha,add2,h1,h2,scale2,separable,h3]
  ring

theorem covariance_pairwise {ι : Type*} [Fintype ι] (p u v : ι → ℝ)
    (hp : ∑ i,p i=1) :
    av2 p p (fun i j => (u i-u j)*(v i-v j)) =
      2*(av p (fun i => u i*v i)-av p u*av p v) := by
  have ha : ∀ i j, (u i-u j)*(v i-v j) =
      u i*v i+u j*v j+(-1)*(u i*v j)+(-1)*(u j*v i) := by intro i j; ring
  have h1 : av2 p p (fun i _ => u i*v i)=av p (fun i => u i*v i) := by
    unfold av2
    simp only [constant p hp]
  have h2 : av2 p p (fun _ j => u j*v j)=av p (fun j => u j*v j) := by
    unfold av2
    exact constant p hp _
  have hs : av2 p p (fun i j => u j*v i)=av p v*av p u := by
    simp_rw [mul_comm (u _) (v _)]
    exact separable p p v u
  simp only [ha,add2,h1,h2,scale2,separable,hs]
  ring

theorem covariance_nonpositive {ι : Type*} [Fintype ι] (p u v : ι → ℝ)
    (hp : ∑ i,p i=1) (hpn : ∀ i,0 ≤ p i)
    (hopp : ∀ i j, (u i-u j)*(v i-v j) ≤ 0) :
    av p (fun i => u i*v i) - av p u*av p v ≤ 0 := by
  have h : av2 p p (fun i j => (u i-u j)*(v i-v j)) ≤ 0 := by
    unfold av2 av
    apply Finset.sum_nonpos
    intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (hpn i)
    exact Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hpn j) (hopp i j))
  rw [covariance_pairwise p u v hp] at h
  linarith

/-- Source score weights u+,u- move oppositely if a increases and b decreases.
Applied at fixed score total, a=t^S+, b=t^S-. -/
theorem opposite_score_weights (a₁ a₂ b₁ b₂ : ℝ)
    (ha : 0 ≤ a₁) (hb : 0 ≤ b₂) (hA : a₁ ≤ a₂) (hB : b₂ ≤ b₁) :
    (a₁/(1+a₁+b₁)-a₂/(1+a₂+b₂)) *
      (b₁/(1+a₁+b₁)-b₂/(1+a₂+b₂)) ≤ 0 := by
  have ha₂ := ha.trans hA
  have hb₁ := hb.trans hB
  have h1 : a₁/(1+a₁+b₁) ≤ a₂/(1+a₂+b₂) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) hb₁,mul_nonneg ha (sub_nonneg.mpr hB)]
  have h2 : b₂/(1+a₂+b₂) ≤ b₁/(1+a₁+b₁) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) ha₂,mul_nonneg hb (sub_nonneg.mpr hA)]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (sub_nonneg.mpr h2)

#print axioms center
#print axioms total_variance
#print axioms variance_mixture_le
#print axioms pairwise_var
#print axioms covariance_pairwise
#print axioms covariance_nonpositive
#print axioms opposite_score_weights


/-- Normalizing a=(E[x^(-g)])^(-1/g) converts the previous tower KL
bound into the actual log-moment Jensen gap, not an assumed expression. -/
theorem normalized_KL_gap {ι : Type*} [Fintype ι]
    (p x : ι → ℝ) (g : ℝ) (hg : 0 < g)
    (hp : ∑ i,p i=1) (hpn : ∀ i,0 ≤ p i)
    (hx : ∀ i,0 < x i) (hx1 : ∀ i,x i ≤ 1) :
    let m := av p (fun i => (x i)^(-g))
    let a := m^(-1/g)
    0 < a ∧ a ≤ 1 ∧
      av p (fun i => (a/x i)^g - 1 - Real.log ((a/x i)^g)) =
        Real.log m + g*av p (fun i => Real.log (x i)) := by
  dsimp only
  let m := av p (fun i => (x i)^(-g))
  let a := m^(-1/g)
  have hm1 : 1 ≤ m := by
    rw [← constant p hp 1]
    unfold m av
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hx i) (hx1 i) (neg_nonpos.mpr hg.le)) (hpn i))
  have hm : 0 < m := zero_lt_one.trans_le hm1
  have ha : 0 < a := Real.rpow_pos_of_pos hm _
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hg.le)
  refine ⟨ha,ha1,?_⟩
  change av p (fun i => (a/x i)^g-1-Real.log ((a/x i)^g)) =
    Real.log m+g*av p (fun i => Real.log (x i))
  have hpow : a^g=m⁻¹ := by
    unfold a
    rw [← Real.rpow_mul hm.le,show (-1/g)*g=(-1:ℝ) by field_simp,Real.rpow_neg_one]
  have hsum : av p (fun i => (a/x i)^g)=1 := by
    have he : ∀ i, (a/x i)^g=m⁻¹*(x i)^(-g) := by
      intro i
      rw [Real.div_rpow ha.le (hx i).le,hpow,Real.rpow_neg (hx i).le,div_eq_mul_inv]
    simp only [he,scale]
    change m⁻¹*m=1
    exact inv_mul_cancel₀ hm.ne'
  have hlog : av p (fun i => Real.log ((a/x i)^g)) =
      g*(Real.log a-av p (fun i => Real.log (x i))) := by
    have he : ∀ i,Real.log ((a/x i)^g)=g*(Real.log a-Real.log (x i)) := by
      intro i
      rw [Real.log_rpow (div_pos ha (hx i)),Real.log_div ha.ne' (hx i).ne']
    simp only [he,scale,sub,constant p hp]
  rw [sub,sub,hsum,constant p hp,hlog]
  have halog : Real.log a=(-1/g)*Real.log m := Real.log_rpow hm _
  rw [halog]
  field_simp
  ring

#print axioms normalized_KL_gap

end FiniteProjection
