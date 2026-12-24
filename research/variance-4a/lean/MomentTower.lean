import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace CubicJensen

theorem bernoulli_sub (r g : ℝ) (hr : 0 ≤ r) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g*(1-r) ≤ 1-r^g := by
  have h := rpow_one_add_le_one_add_mul_self (s:=r-1) (by linarith) hg0 hg1
  rw [show 1+(r-1)=r by ring] at h
  linarith

noncomputable def H (a g x : ℝ) : ℝ := a^g * x^(-g) - 1 + g * Real.log (x/a)

theorem H_eq (a g x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    H a g x = (a/x)^g - 1 - Real.log ((a/x)^g) := by
  rw [H,
    Real.log_rpow (div_pos ha hx), Real.log_div hx.ne' ha.ne', Real.log_div ha.ne' hx.ne', Real.div_rpow ha.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  ring

theorem H_deriv (a g x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (H a g) (g / x * (1 - (a/x)^g)) x := by
  have hxpow := Real.hasDerivAt_rpow_const (x:=x) (p:=-g) (Or.inl hx.ne')
  have logder := Real.hasDerivAt_log hx.ne'
  have logder' := ((hasDerivAt_id x).div_const a).log (div_ne_zero hx.ne' ha.ne')
  have h := ((hxpow.const_mul (a^g)).sub_const 1).add (logder'.const_mul g)
  convert h using 1
  · rfl
  simp only [id_eq]
  rw [Real.div_rpow ha.le hx.le, Real.rpow_sub hx, Real.rpow_neg hx.le, Real.rpow_one]
  field_simp
  ring

theorem H_deriv_lower (a g x : ℝ) (ha : 0 < a) (hx : 0 < x) (_hx1 : x ≤ 1)
    (hax : a ≤ x) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g^2*(x-a)*(3-2*x) ≤ g / x * (1-(a/x)^g) := by
  have hb := bernoulli_sub (a/x) g (div_nonneg ha.le hx.le) hg0 hg1
  have h1 := mul_le_mul_of_nonneg_left hb (div_nonneg hg0 hx.le)
  have h2 : (3-2*x)*x^2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg (1-x)) (show 0 ≤ 1+2*x by linarith)]
  calc
    _ ≤ g^2*(x-a)/x^2 := (le_div_iff₀ (sq_pos_of_pos hx)).2 (by
      nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hax))])
    _ = g/x*(g*(1-a/x)) := by field_simp
    _ ≤ _ := h1

theorem H_deriv_upper (a g x : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hx : 0 < x)
    (hxa : x ≤ a) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g / x * (1-(a/x)^g) ≤ g^2*(x-a)*(3-a-x) := by
  have hr : 1 ≤ a/x := (one_le_div hx).2 hxa
  have hz : 1 ≤ (a/x)^g := Real.one_le_rpow hr hg0
  have hpos : 0 < (a/x)^g := Real.rpow_pos_of_pos (div_pos ha hx) _
  have hid : ((a/x)^g)⁻¹ = (x/a)^g := by
    rw [← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  have hb := bernoulli_sub (x/a) g (div_nonneg hx.le ha.le) hg0 hg1
  rw [← hid] at hb
  have hle : 1-((a/x)^g)⁻¹ ≤ (a/x)^g-1 := by
    have h := div_nonneg (sq_nonneg ((a/x)^g-1)) hpos.le
    have heq : ((a/x)^g-1)^2/((a/x)^g) = (a/x)^g-2+((a/x)^g)⁻¹ := by field_simp; ring
    rw [heq] at h
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hb.trans hle) (div_nonneg hg0 hx.le)
  have hx1 : x ≤ 1 := hxa.trans ha1
  have h2 : (3-a-x)*(a*x) ≤ 1 := by
    have hA : 0 ≤ 1-a := by linarith
    have hX : 0 ≤ 1-x := by linarith
    have hAX : 0 ≤ (1-a)*(1-x) := mul_nonneg hA hX
    nlinarith [mul_nonneg (sq_nonneg (1-a)) hx.le,
      mul_nonneg (sq_nonneg (1-x)) ha.le, hAX]
  calc
    _ ≤ -(g/x*(g*(1-x/a))) := by linarith
    _ = -(g^2*(a-x)/(a*x)) := by field_simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hxa))
      have h' : g^2*(a-x)*(3-a-x) ≤ g^2*(a-x)/(a*x) :=
        (le_div_iff₀ (mul_pos ha hx)).2 (by nlinarith)
      linarith




noncomputable def Q (a g u v x : ℝ) : ℝ :=
  g^2/2 * (x-a)^2 * (1+u*(1-a)+v*(1-x))

theorem Q_deriv (a g u v x : ℝ) :
    HasDerivAt (Q a g u v)
    (g^2*(x-a)*(1+u*(1-a)+v*(1-x)-v*(x-a)/2)) x := by
  have h1 := ((hasDerivAt_id x).sub_const a).pow 2
  have h2 := ((hasDerivAt_const x (1+u*(1-a))).add
    (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).const_mul v))
  have h := (h1.mul h2).const_mul (g^2/2)
  convert h using 1
  · funext y
    simp [Q]
    ring
  · simp
    ring

theorem cubic_bound (a g x : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hx : 0 < x) (hx1 : x ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g^2/2 * (x-a)^2 * (1+ (2/3:ℝ)*(2-a-x)) ≤ H a g x := by
  have hzero : H a g a = 0 := by rw [H_eq a g a ha ha]; simp [div_self ha.ne']
  rcases le_total a x with hax | hxa
  · let f := fun y => H a g y - Q a g (2/3) (4/3) y
    have hd (y : ℝ) (hy : 0 < y) :
        HasDerivAt f (g/y*(1-(a/y)^g) - g^2*(y-a)*(3-2*y)) y := by
      convert (H_deriv a g y ha hy).sub (Q_deriv a g (2/3) (4/3) y) using 1; ring
    have hm : MonotoneOn f (Set.Icc a x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a x)
      · intro y hy
        exact (hd y (ha.trans_le hy.1)).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        exact (hd y (ha.trans hy.1)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hd y (ha.trans hy.1)).deriv]
        exact sub_nonneg.mpr (H_deriv_lower a g y ha (ha.trans hy.1)
          (hy.2.le.trans hx1) hy.1.le hg0 hg1)
    have h := hm (show a ∈ Set.Icc a x from ⟨le_rfl,hax⟩)
      (show x ∈ Set.Icc a x from ⟨hax,le_rfl⟩) hax
    dsimp [f] at h
    rw [hzero] at h
    simp [Q] at h
    have hh : 0 ≤ g^2/2*(x-a)^2*((2/3:ℝ)*(1-x)) := by positivity
    nlinarith
  · let f := fun y => H a g y - Q a g (4/3) (2/3) y
    have hd (y : ℝ) (hy : 0 < y) :
        HasDerivAt f (g/y*(1-(a/y)^g) - g^2*(y-a)*(3-a-y)) y := by
      convert (H_deriv a g y ha hy).sub (Q_deriv a g (4/3) (2/3) y) using 1; ring
    have hm : AntitoneOn f (Set.Icc x a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x a)
      · intro y hy
        exact (hd y (hx.trans_le hy.1)).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        exact (hd y (hx.trans hy.1)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hd y (hx.trans hy.1)).deriv]
        exact sub_nonpos.mpr (H_deriv_upper a g y ha ha1 (hx.trans hy.1) hy.2.le hg0 hg1)
    have h := hm (show x ∈ Set.Icc x a from ⟨le_rfl,hxa⟩)
      (show a ∈ Set.Icc x a from ⟨hxa,le_rfl⟩) hxa
    dsimp [f] at h
    rw [hzero] at h
    simp [Q] at h
    have hh : 0 ≤ g^2/2*(x-a)^2*((2/3:ℝ)*(1-a)) := by positivity
    nlinarith

theorem difference_bounds (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (r^2-s^2)^2*(r^2+s^2) ≤ (r^3-s^3)^2 ∧
    (r^3-s^3)^2 ≤ (9/8:ℝ)*(r^2-s^2)^2*(r^2+s^2) := by
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (r-s)) (mul_nonneg (sq_nonneg r) (sq_nonneg s))]
  · nlinarith [mul_nonneg (pow_nonneg (sq_nonneg (r-s)) 2) (show 0 ≤ r^2+4*r*s+s^2 by positivity)]

theorem sharpened_discount_kl (x a g : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g^2/2 * ((x-a)^2 + (16/27:ℝ) *
      ((Real.sqrt (1-x))^3-(Real.sqrt (1-a))^3)^2)
      ≤ (a/x)^g - 1 - Real.log ((a/x)^g) := by
  have h := cubic_bound a g x ha ha1 hx hx1 hg0 hg1
  rw [H_eq a g x ha hx] at h
  have hdiff := (difference_bounds (Real.sqrt (1-x)) (Real.sqrt (1-a))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).2
  rw [Real.sq_sqrt (sub_nonneg.mpr hx1),Real.sq_sqrt (sub_nonneg.mpr ha1)] at hdiff
  have hh := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ g^2/2*(16/27:ℝ) by positivity)
  nlinarith

theorem shift_increment (u v t : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (ht : 0 ≤ t) :
    v^(3/2:ℝ) - u^(3/2:ℝ) ≤ (v+t)^(3/2:ℝ)-(u+t)^(3/2:ℝ) := by
  let f := fun y : ℝ => (y+t)^(3/2:ℝ)-y^(3/2:ℝ)
  have hd (y : ℝ) :
      HasDerivAt f ((3/2:ℝ)*((y+t)^(1/2:ℝ)-y^(1/2:ℝ))) y := by
    convert (((hasDerivAt_id y).add_const t).rpow_const (Or.inr (by norm_num : (1:ℝ) ≤ 3/2))).sub
      (Real.hasDerivAt_rpow_const (x:=y) (p:=3/2) (Or.inr (by norm_num))) using 1
    · rfl
    · simp only [id_eq,one_mul,show (3/2:ℝ)-1=1/2 by norm_num]
      ring
  have hf : MonotoneOn f (Set.Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
    · intro y hy; exact (hd y).continuousAt.continuousWithinAt
    · intro y hy; exact (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hd y).deriv]
      exact mul_nonneg (by norm_num)
        (sub_nonneg.mpr (Real.rpow_le_rpow (hu.trans hy.1.le) (by linarith) (by norm_num)))
  have h := hf (show u ∈ Set.Icc u v from ⟨le_rfl,huv⟩)
    (show v ∈ Set.Icc u v from ⟨huv,le_rfl⟩) huv
  dsimp [f] at h
  linarith

#print axioms shift_increment
#print axioms cubic_bound
#print axioms difference_bounds
#print axioms sharpened_discount_kl


open scoped BigOperators

noncomputable def av {ι : Type*} [Fintype ι] (p z : ι → ℝ) : ℝ :=
  ∑ i, p i * z i

noncomputable def var {ι : Type*} [Fintype ι] (p z : ι → ℝ) : ℝ :=
  av p (fun i => (z i-av p z)^2)

theorem center_identity {ι : Type*} [Fintype ι] (p z : ι → ℝ)
    (hp : ∑ i, p i = 1) (c : ℝ) :
    av p (fun i => (z i-c)^2) = var p z + (av p z-c)^2 := by
  have expand (d : ℝ) : av p (fun i => (z i-d)^2) =
      av p (fun i => (z i)^2)-2*d*av p z+d^2 := by
    unfold av
    simp only [show ∀ i, p i * (z i-d)^2 = p i*(z i)^2-(2*d)*(p i*z i)+p i*d^2 by intro; ring,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hp,one_mul]
  rw [expand, var, expand]
  ring

theorem av_cubic_gap {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (hp : ∑ i, p i = 1) (hpn : ∀ i, 0 ≤ p i)
    (hx : ∀ i, 0 < x i) (hx1 : ∀ i, x i ≤ 1)
    (a g : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g^2/2 * (var p x+(16/27:ℝ)*var p (fun i => (Real.sqrt (1-x i))^3))
      ≤ av p (fun i => (a/x i)^g - 1 - Real.log ((a/x i)^g)) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (sharpened_discount_kl (x i) a g (hx i) (hx1 i)
      ha ha1 hg0 hg1) (hpn i))
  have h' : g^2/2 * (av p (fun i => (x i-a)^2) + (16/27:ℝ) *
      av p (fun i => ((Real.sqrt (1-x i))^3-(Real.sqrt (1-a))^3)^2)) ≤
        av p (fun i => (a/x i)^g-1-Real.log ((a/x i)^g)) := by
    unfold av
    rw [Finset.mul_sum]
    have heq : ∀ i, p i*(g^2/2*((x i-a)^2+(16/27:ℝ)*
        ((Real.sqrt (1-x i))^3-(Real.sqrt (1-a))^3)^2)) =
        g^2/2*(p i*(x i-a)^2+(16/27:ℝ)*p i*((Real.sqrt (1-x i))^3-(Real.sqrt (1-a))^3)^2) := by
      intro i; ring
    simp only [heq, Finset.sum_add_distrib,← Finset.mul_sum] at h
    -- rearrange the factor passed to Finset.sum
    simpa only [mul_assoc] using h
  rw [center_identity p x hp a, center_identity p (fun i => (Real.sqrt (1-x i))^3) hp] at h'
  apply le_trans _ h'
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := sq_nonneg (av p x-a)
  have h2 := sq_nonneg (av p (fun i => (Real.sqrt (1-x i))^3)-(Real.sqrt (1-a))^3)
  linarith

#print axioms center_identity
#print axioms av_cubic_gap


noncomputable def P (u v : ℝ) : ℝ :=
  (v-u)^2/2 + (v^3-3*v*u^2+2*u^3)/3 + (v^4-4*v*u^3+3*u^4)/4

theorem P_zero (v : ℝ) : P v v = 0 := by unfold P; ring

theorem P_deriv_u (u v : ℝ) : HasDerivAt (fun u => P u v)
    ((u-v)*(1+2*u+3*u^2)) u := by
  unfold P
  have hi := hasDerivAt_id u
  have h1 := (((hasDerivAt_const u v).sub hi).pow 2).div_const 2
  have h2 := (((hasDerivAt_const u (v^3)).sub ((hi.pow 2).const_mul (3*v))).add
    ((hi.pow 3).const_mul 2)).div_const 3
  have h3 := (((hasDerivAt_const u (v^4)).sub ((hi.pow 3).const_mul (4*v))).add
    ((hi.pow 4).const_mul 3)).div_const 4
  convert (h1.add h2).add h3 using 1
  · rfl
  · simp
    ring

theorem P_deriv_v (u v : ℝ) : HasDerivAt (P u)
    ((v-u)*(1+v+u+v^2+v*u+u^2)) v := by
  unfold P
  have hi := hasDerivAt_id v
  have h1 := ((hi.sub_const u).pow 2).div_const 2
  have h2 := (((hi.pow 3).sub (hi.const_mul (3*u^2))).add_const (2*u^3)).div_const 3
  have h3 := (((hi.pow 4).sub (hi.const_mul (4*u^3))).add_const (3*u^4)).div_const 4
  convert (h1.add h2).add h3 using 1
  · funext y
    simp
    ring
  · simp
    ring

theorem P_squares (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
    (v-u)^2/2 + ((Real.sqrt v)^3-(Real.sqrt u)^3)^2/3 +
      (v^2-u^2)^2/4 ≤ P u v := by
  have hv : 0 ≤ v := hu.trans huv
  have hr := Real.sq_sqrt hu
  have hs := Real.sq_sqrt hv
  have hnn : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
  have hnn' : 0 ≤ Real.sqrt v := Real.sqrt_nonneg _
  rw [← hr,← hs] -- reduce to polynomial squares
  simp only [Real.sqrt_sq hnn, Real.sqrt_sq hnn']
  unfold P
  have h1 : 0 ≤ (Real.sqrt u)^3*(Real.sqrt v-Real.sqrt u)^2*
      (2*Real.sqrt v+Real.sqrt u) := by positivity
  have h2 : 0 ≤ (Real.sqrt u)^4*((Real.sqrt v)^2-(Real.sqrt u)^2)^2 := by positivity
  nlinarith

theorem H_deriv_lower2 (a g x : ℝ) (ha : 0 < a) (hx : 0 < x) (hx1 : x ≤ 1)
    (hax : a ≤ x) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g^2*(x-a)*(1+2*(1-x)+3*(1-x)^2) ≤ g / x * (1-(a/x)^g) := by
  have hb := bernoulli_sub (a/x) g (div_nonneg ha.le hx.le) hg0 hg1
  have h1 := mul_le_mul_of_nonneg_left hb (div_nonneg hg0 hx.le)
  have h2 : (1+2*(1-x)+3*(1-x)^2)*x^2 ≤ 1 := by
    nlinarith [mul_nonneg (pow_nonneg (sub_nonneg.mpr hx1) 3) (show 0 ≤ 1+3*x by linarith)]
  calc
    _ ≤ g^2*(x-a)/x^2 := (le_div_iff₀ (sq_pos_of_pos hx)).2 (by
      nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hax))])
    _ = g/x*(g*(1-a/x)) := by field_simp
    _ ≤ _ := h1

theorem H_deriv_upper2 (a g x : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hx : 0 < x)
    (hxa : x ≤ a) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g / x * (1-(a/x)^g) ≤ g^2*(x-a)*
      (1+(1-x)+(1-a)+(1-x)^2+(1-x)*(1-a)+(1-a)^2) := by
  have hr : 1 ≤ a/x := (one_le_div hx).2 hxa
  have hpos : 0 < (a/x)^g := Real.rpow_pos_of_pos (div_pos ha hx) _
  have hid : ((a/x)^g)⁻¹ = (x/a)^g := by
    rw [← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  have hb := bernoulli_sub (x/a) g (div_nonneg hx.le ha.le) hg0 hg1
  rw [← hid] at hb
  have hle : 1-((a/x)^g)⁻¹ ≤ (a/x)^g-1 := by
    have h := div_nonneg (sq_nonneg ((a/x)^g-1)) hpos.le
    have heq : ((a/x)^g-1)^2/((a/x)^g) = (a/x)^g-2+((a/x)^g)⁻¹ := by field_simp; ring
    rw [heq] at h
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hb.trans hle) (div_nonneg hg0 hx.le)
  have hx1 : x ≤ 1 := hxa.trans ha1
  have hA : 0 ≤ 1-a := by linarith
  have hX : 0 ≤ 1-x := by linarith
  let pa := 1+(1-a)+(1-a)^2
  let px := 1+(1-x)+(1-x)^2
  have hpa : 0 ≤ pa := by dsimp [pa]; positivity
  have hpx : 0 ≤ px := by dsimp [px]; positivity
  have hpa1 : pa*a ≤ 1 := by dsimp [pa]; nlinarith [pow_nonneg hA 3]
  have hpx1 : px*x ≤ 1 := by dsimp [px]; nlinarith [pow_nonneg hX 3]
  have hprod : (pa*a)*(px*x) ≤ 1 := by
    nlinarith [mul_nonneg (mul_nonneg hpa ha.le) (sub_nonneg.mpr hpx1)]
  have hpoly : (1+(1-x)+(1-a)+(1-x)^2+(1-x)*(1-a)+(1-a)^2) ≤ pa*px := by
    dsimp [pa,px]
    nlinarith [mul_nonneg (sq_nonneg (1-x)) hA,mul_nonneg (sq_nonneg (1-a)) hX,
      mul_nonneg (sq_nonneg (1-x)) (sq_nonneg (1-a))]
  have h2 : (1+(1-x)+(1-a)+(1-x)^2+(1-x)*(1-a)+(1-a)^2)*(a*x) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hpoly (mul_nonneg ha.le hx.le)
    nlinarith
  calc
    _ ≤ -(g/x*(g*(1-x/a))) := by linarith
    _ = -(g^2*(a-x)/(a*x)) := by field_simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hxa))
      have h' : g^2*(a-x)*(1+(1-x)+(1-a)+(1-x)^2+(1-x)*(1-a)+(1-a)^2) ≤
          g^2*(a-x)/(a*x) := (le_div_iff₀ (mul_pos ha hx)).2 (by nlinarith)
      linarith


theorem tower_bound (a g x : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hx : 0 < x) (hx1 : x ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g^2*((x-a)^2/2 + ((Real.sqrt (1-x))^3-(Real.sqrt (1-a))^3)^2/3 +
      ((1-x)^2-(1-a)^2)^2/4) ≤ H a g x := by
  have hzero : H a g a = 0 := by rw [H_eq a g a ha ha]; simp [div_self ha.ne']
  rcases le_total a x with hax | hxa
  · let f := fun y => H a g y - g^2 * P (1-y) (1-a)
    have hd (y : ℝ) (hy : 0 < y) :
        HasDerivAt f (g/y*(1-(a/y)^g) - g^2*(y-a)*(1+2*(1-y)+3*(1-y)^2)) y := by
      have hp := (P_deriv_u (1-y) (1-a)).comp y ((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y))
      convert (H_deriv a g y ha hy).sub (hp.const_mul (g^2)) using 1
      · rfl
      · simp
        ring
    have hm : MonotoneOn f (Set.Icc a x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a x)
      · intro y hy
        exact (hd y (ha.trans_le hy.1)).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        exact (hd y (ha.trans hy.1)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hd y (ha.trans hy.1)).deriv]
        exact sub_nonneg.mpr (H_deriv_lower2 a g y ha (ha.trans hy.1)
          (hy.2.le.trans hx1) hy.1.le hg0 hg1)
    have h := hm (show a ∈ Set.Icc a x from ⟨le_rfl,hax⟩)
      (show x ∈ Set.Icc a x from ⟨hax,le_rfl⟩) hax
    dsimp [f] at h
    rw [hzero,P_zero] at h
    have hh := mul_le_mul_of_nonneg_left
      (P_squares (1-x) (1-a) (by linarith) (by linarith)) (sq_nonneg g)
    nlinarith
  · let f := fun y => H a g y - g^2 * P (1-a) (1-y)
    have hd (y : ℝ) (hy : 0 < y) :
        HasDerivAt f (g/y*(1-(a/y)^g) - g^2*(y-a)*
          (1+(1-y)+(1-a)+(1-y)^2+(1-y)*(1-a)+(1-a)^2)) y := by
      have hp := (P_deriv_v (1-a) (1-y)).comp y ((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y))
      convert (H_deriv a g y ha hy).sub (hp.const_mul (g^2)) using 1
      · rfl
      · simp
        ring
    have hm : AntitoneOn f (Set.Icc x a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x a)
      · intro y hy
        exact (hd y (hx.trans_le hy.1)).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        exact (hd y (hx.trans hy.1)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hd y (hx.trans hy.1)).deriv]
        exact sub_nonpos.mpr (H_deriv_upper2 a g y ha ha1 (hx.trans hy.1) hy.2.le hg0 hg1)
    have h := hm (show x ∈ Set.Icc x a from ⟨le_rfl,hxa⟩)
      (show a ∈ Set.Icc x a from ⟨hxa,le_rfl⟩) hxa
    dsimp [f] at h
    rw [hzero,P_zero] at h
    have hh := mul_le_mul_of_nonneg_left
      (P_squares (1-a) (1-x) (by linarith) (by linarith)) (sq_nonneg g)
    nlinarith

theorem discount_tower_2 (x a g : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g^2*((x-a)^2/2 + ((Real.sqrt (1-x))^3-(Real.sqrt (1-a))^3)^2/3 +
      ((1-x)^2-(1-a)^2)^2/4) ≤ (a/x)^g-1-Real.log ((a/x)^g) := by
  rw [← H_eq a g x ha hx]
  exact tower_bound a g x ha ha1 hx hx1 hg0 hg1

#print axioms P_squares
#print axioms H_deriv_lower2
#print axioms H_deriv_upper2
#print axioms tower_bound
#print axioms discount_tower_2


theorem square_shift_increment (u v t : ℝ) (huv : u ≤ v) (ht : 0 ≤ t) :
    v^2-u^2 ≤ (v+t)^2-(u+t)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) ht]

theorem av_tower_gap {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (hp : ∑ i, p i = 1) (hpn : ∀ i, 0 ≤ p i)
    (hx : ∀ i, 0 < x i) (hx1 : ∀ i, x i ≤ 1)
    (a g : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g^2 * (var p x/2+var p (fun i => (Real.sqrt (1-x i))^3)/3+
      var p (fun i => (1-x i)^2)/4)
      ≤ av p (fun i => (a/x i)^g-1-Real.log ((a/x i)^g)) := by
  let F := fun i => (Real.sqrt (1-x i))^3
  let G := fun i => (1-x i)^2
  let fc := (Real.sqrt (1-a))^3
  let gc := (1-a)^2
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (discount_tower_2 (x i) a g (hx i) (hx1 i)
      ha ha1 hg0 hg1) (hpn i))
  have h' : g^2 * (av p (fun i => (x i-a)^2)/2 +
      av p (fun i => (F i-fc)^2)/3 + av p (fun i => (G i-gc)^2)/4) ≤
      av p (fun i => (a/x i)^g-1-Real.log ((a/x i)^g)) := by
    have heq : ∀ i, p i*(g^2*((x i-a)^2/2+((Real.sqrt (1-x i))^3-
        (Real.sqrt (1-a))^3)^2/3+((1-x i)^2-(1-a)^2)^2/4)) =
        g^2*(p i*(x i-a)^2/2+p i*(F i-fc)^2/3+p i*(G i-gc)^2/4) := by
      intro; dsimp [F,G,fc,gc]; ring
    unfold av
    simp only [heq,Finset.sum_add_distrib,← Finset.mul_sum] at h
    simpa only [div_eq_mul_inv,Finset.sum_mul] using h
  rw [center_identity p x hp a,center_identity p F hp fc,center_identity p G hp gc] at h'
  apply le_trans _ h'
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg g)
  have h1 := sq_nonneg (av p x - a)
  have h2 := sq_nonneg (av p F - fc)
  have h3 := sq_nonneg (av p G - gc)
  change var p x/2+var p F/3+var p G/4 ≤ _
  linarith

#print axioms square_shift_increment
#print axioms av_tower_gap

end CubicJensen
