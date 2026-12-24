import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open scoped BigOperators

namespace OuterAssembly

def z : ℚ := 2230432363468/1000000000000
def γ : ℚ := 50178258363/68719476736
def Lfloor : ℚ := 28877351119408753638/1000000000000000000
def Gfloor : ℚ := 1685139712501266/1000000000000000000

def logZlo : ℚ := 802195451641995721/1000000000000000000
def logZhi : ℚ := 802195451641995722/1000000000000000000
def log3hi : ℚ := 1098612288668109692/1000000000000000000

def logSeries (q : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, q^(2*i+1)/(2*(i:ℚ)+1)

def logError (q : ℚ) (n : ℕ) : ℚ :=
  q^(2*n+1)/(1-q^2)

theorem rational_log_interval (q l u : ℚ) (n : ℕ) (hq : 0 ≤ q) (hq1 : q < 1)
    (hl : l < 2*logSeries q n)
    (hu : 2*(logSeries q n+logError q n)<u) :
    (l:ℝ) < Real.log ((1+(q:ℝ))/(1-(q:ℝ))) ∧
      Real.log ((1+(q:ℝ))/(1-(q:ℝ))) < (u:ℝ) := by
  have hq0 : 0 ≤ (q:ℝ) := by exact_mod_cast hq
  have hqR : (q:ℝ) < 1 := by exact_mod_cast hq1
  have hs := Real.sum_range_le_log_div hq0 hqR n
  have ht := Real.log_div_le_sum_range_add hq0 hqR n
  have hl' : (l:ℝ)<2*(logSeries q n:ℝ) := by exact_mod_cast hl
  have hu' : 2*((logSeries q n:ℝ)+(logError q n:ℝ))<(u:ℝ) := by exact_mod_cast hu
  have hc : (logSeries q n:ℝ) =
      ∑ i ∈ Finset.range n, (q:ℝ)^(2*i+1)/(2*(i:ℝ)+1) := by
    unfold logSeries
    push_cast
    rfl
  have he : (logError q n:ℝ)=(q:ℝ)^(2*n+1)/(1-(q:ℝ)^2) := by unfold logError; push_cast; rfl
  rw [hc] at hl' hu'
  rw [he] at hu'
  constructor <;> linarith

-- These rational endpoint checks use the weaker Mathlib remainder bound
-- than the prior 1/(2n+1) geometric-tail certificate, and still pass.
theorem z_series_lower : logZlo < 2*logSeries ((z-1)/(z+1)) 40 := by decide +kernel
theorem z_series_upper : 2*(logSeries ((z-1)/(z+1)) 40+logError ((z-1)/(z+1)) 40) < logZhi := by decide +kernel
theorem three_series_upper : 2*(logSeries (1/2) 40+logError (1/2) 40) < log3hi := by decide +kernel

theorem actual_log_z_interval :
    (logZlo:ℝ) < Real.log (z:ℝ) ∧ Real.log (z:ℝ)<(logZhi:ℝ) := by
  have h := rational_log_interval ((z-1)/(z+1)) logZlo logZhi 40 (by decide +kernel) (by decide +kernel)
    z_series_lower z_series_upper
  have he : (1+(((z-1)/(z+1):ℚ):ℝ))/(1-(((z-1)/(z+1):ℚ):ℝ))=(z:ℝ) := by
    norm_num [z]
  rw [he] at h
  exact h

theorem actual_log_three_upper : Real.log (3:ℝ)<(log3hi:ℝ) := by
  have h := (rational_log_interval (1/2) 0 log3hi 40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    three_series_upper).2
  norm_num at h
  exact h

/-- Numerical margin on actual real logarithms, not merely an integer
certificate comparison with an assumed log grid. -/
theorem actual_positive_margin : 0 < (Lfloor:ℝ)+(Gfloor:ℝ)-36*Real.log (z:ℝ) := by
  have hz := actual_log_z_interval.2
  have h : 36*(logZhi:ℝ)<(Lfloor:ℝ)+(Gfloor:ℝ) := by norm_num [logZhi,Lfloor,Gfloor]
  linarith

theorem actual_gamma_compatible : (γ:ℝ)<Real.logb 3 (z:ℝ) := by
  rw [← Real.log_div_log]
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3))).2
  have h1 := actual_log_z_interval.1
  have h2 := actual_log_three_upper
  have hγ : 0 < (γ:ℝ) := by norm_num [γ]
  have h3 := mul_lt_mul_of_pos_left h2 hγ
  have h4 : (γ:ℝ)*(log3hi:ℝ)<(logZlo:ℝ) := by norm_num [γ,log3hi,logZlo]
  linarith

/-- The last bootstrap step can avoid an unformalized limiting continuity
argument. Given all strict admissible lambda inequalities, choose an
explicit strictly smaller lambda with log distance small enough. -/
theorem strict_bootstrap (Λ z0 : ℝ) (L : ℝ → ℝ) (G : ℝ)
    (hΛ : 1<Λ) (_hz : 1<z0)
    (outer : ∀ lam, 1<lam → lam<Λ → lam<z0 →
      36*Real.log Λ ≥ L lam+G+Real.log (lam/z0))
    (loss : ∀ lam, 1<lam → lam≤z0 →
      L lam≥L z0+14*Real.log (lam/z0))
    (margin : 0<L z0+G-36*Real.log z0) : z0<Λ := by
  by_contra! hbad
  let d := min ((Real.log Λ)/2) ((L z0+G-36*Real.log z0)/30)
  have hl : 0<Real.log Λ := Real.log_pos hΛ
  have hd : 0<d := lt_min (by linarith) (by linarith)
  have hd1 : d ≤ Real.log Λ/2 := min_le_left _ _
  have hd2 : d ≤ (L z0+G-36*Real.log z0)/30 := min_le_right _ _
  let lam := Real.exp (Real.log Λ-d)
  have hlam1 : 1<lam := Real.one_lt_exp_iff.mpr (by linarith)
  have hlamΛ : lam<Λ := by
    dsimp [lam]
    exact (Real.exp_lt_exp.mpr (show Real.log Λ-d<Real.log Λ by linarith)).trans_eq
      (Real.exp_log (by linarith))
  have hlamz : lam<z0 := hlamΛ.trans_le hbad
  have ho := outer lam hlam1 hlamΛ hlamz
  have hb := loss lam hlam1 hlamz.le
  have hρ : Real.log (lam/z0)=Real.log Λ-d-Real.log z0 := by
    rw [Real.log_div (by linarith : lam≠0) (by linarith : z0≠0)]
    dsimp [lam]
    rw [Real.log_exp]
  rw [hρ] at ho hb
  have hlog : Real.log Λ≤Real.log z0 := Real.log_le_log (by linarith) hbad
  linarith

/-- Direct terminal theorem at pinned trial: L(z) and G certified by
external exact construction/rate arguments suffice if outer transfer and
loss estimates have been established. All remaining hypotheses exposed. -/
theorem pinned_trial_bootstrap (Λ : ℝ) (L : ℝ → ℝ) (G : ℝ)
    (hΛ : 1<Λ)
    (outer : ∀ lam, 1<lam → lam<Λ → lam<(z:ℝ) →
      36*Real.log Λ ≥ L lam+G+Real.log (lam/(z:ℝ)))
    (loss : ∀ lam, 1<lam → lam≤(z:ℝ) →
      L lam≥L (z:ℝ)+14*Real.log (lam/(z:ℝ)))
    (hL : (Lfloor:ℝ)≤L (z:ℝ)) (hG : (Gfloor:ℝ)≤G) : (z:ℝ)<Λ := by
  exact strict_bootstrap Λ (z:ℝ) L G hΛ (by norm_num [z]) outer loss
    (by linarith [actual_positive_margin])

/-- Passing from fixed height to unbounded height with bounded endpoint
loss. This is the exact algebraic second limit of Lu (ineq); it requires
only the stated per-height inequality, and does not assume its proof. -/
theorem height_limit (l L G R C : ℝ)
    (h : ∀ n : ℕ, 4≤n →
      (36*(n:ℝ)+7)*l ≥ (n:ℝ)*L+((n:ℝ)-4)*G+(n:ℝ)*R-C) :
    36*l≥L+G+R := by
  by_contra! hb
  let δ := L+G+R-36*l
  have hd : 0<δ := by dsimp [δ]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (max 4 ((7*l+4*G+C)/δ))
  have h4 : (4:ℝ)≤(n:ℝ) := (le_max_left _ _).trans hn.le
  have hn4 : (4:ℕ)≤n := by exact_mod_cast h4
  have h₂ := h n hn4
  have hq : (7*l+4*G+C)/δ < n := (le_max_right _ _).trans_lt hn
  have hs := (div_lt_iff₀ hd).mp hq
  dsimp [δ] at hs
  nlinarith

/-- Passing from a finite-N inequality with arbitrary per-chain error to
the exact fixed-height inequality. N scaling already divided by positive N.
The cap existence argument must supply h for every positive epsilon. -/
theorem finite_error_limit (A B : ℝ)
    (h : ∀ ε : ℝ, 0<ε → A ≥ B-ε) : A≥B := by
  by_contra! hb
  have hh := h ((B-A)/2) (by linarith)
  linarith

#print axioms z_series_lower
#print axioms z_series_upper
#print axioms three_series_upper
#print axioms actual_log_z_interval
#print axioms actual_log_three_upper
#print axioms actual_positive_margin
#print axioms actual_gamma_compatible
#print axioms strict_bootstrap
#print axioms pinned_trial_bootstrap
#print axioms height_limit
#print axioms finite_error_limit

end OuterAssembly
