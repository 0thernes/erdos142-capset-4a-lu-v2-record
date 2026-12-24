import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace TaggedMass

def x : ℚ := 5226272/100000000
def y : ℚ := 4970677/100000000
def p : ℚ := 51047286/100000000
def u : ℚ := 16779382/100000000
def v : ℚ := 33515325/100000000
def r : ℚ := 116058277/100000000
def ζ : ℚ := 1/3327
def d : ℚ := (1-ζ)/(1+r)
def e : ℚ := r*d
def bR : ℚ := 1-2*x
def bH : ℚ := 1-2*y
def H₀ : ℚ := d*u+ζ*v
def R₀ : ℚ := (e*(1-p)+H₀*(1-bH*p))/(bR*p)
def Z : ℚ := 1+H₀+R₀
def πR : ℚ := R₀/Z
def πH : ℚ := H₀/Z
def πM : ℚ := 1/Z

def R₁ : ℚ := πH*bH*(1-p)
def R₂ : ℚ := R₁*bR*(1-p)
def Rother : ℚ := πR-R₁-R₂

abbrev State := ℚ × ℚ × ℚ × ℚ × ℚ

def initial : State := (πR,0,0,πH,πM)
def stationary : State := (Rother,R₁,R₂,πH,πM)

/-- The three R subgroups: previous row HBR, previous two HBR/RBR,
and all other. Each ordinary subgroup uses the same fixed B and continuation
proportions, exactly as the source's tag-frequency construction. -/
def step (s : State) : State :=
  let (r0,r1,r2,H,M) := s
  let R := r0+r1+r2
  (R*(1-bR)+(r0+r2)*bR*(1-p)+H*(1-bH)+M*e*(1-p),
   H*bH*(1-p), r1*bR*(1-p), M*(d*u+ζ*v),
   R*bR*p+H*bH*p+M*(d*(1-u)+e*p+ζ*(1-v)))

def tag1 : ℚ := R₁/πR
def tag2 : ℚ := R₂/πR
def sharedT1 : ℚ := R₁*bR*(1-p)*bR/(πR*bR)
def freeT1 : ℚ := tag1-sharedT1

theorem exact_stationary : step stationary=stationary := by decide +kernel

theorem exact_history_warmup : step (step initial)=stationary := by decide +kernel

theorem p1_p2 : tag2=tag1*bR*(1-p) := by decide +kernel

theorem sharedT1_eq_tag2 : sharedT1=tag2 := by decide +kernel

theorem valid_probabilities : 0 < sharedT1 ∧ 0 < freeT1 ∧ 0 < tag2 ∧
    0 < 1-tag1-tag2 ∧ sharedT1+freeT1+tag2+(1-tag1-tag2)=1 := by decide +kernel

theorem actual_D_fraction : πM*d/(πM*d+πH*bH) = d/(d+H₀*bH) := by decide +kernel

/-- If the outer Lu inequality and bootstrap limit have been established,
positive rational margin contradicts a nonpositive log ratio. This is only
the algebraic final step, not a proof of either limit. -/
theorem bootstrap_contradiction (L G l : ℝ) (h : 21*l ≥ L+G) (hbad : l ≤ 0)
    (hm : 0 < L+G) : False := by linarith

#print axioms exact_stationary
#print axioms exact_history_warmup
#print axioms p1_p2
#print axioms sharedT1_eq_tag2
#print axioms valid_probabilities
#print axioms actual_D_fraction
#print axioms bootstrap_contradiction

end TaggedMass
