import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
namespace LuBridge

/-- Relevant row identity: ordinary A/C, both B transitions, and marked D/E/Z.
A/C are kept distinct only for score classes; input type is explicit for B. -/
inductive Row where
  | RA | RC | HA | HC | RBR | RBM | HBR | HBM | DH | DM | ER | EM | ZH | ZM
  deriving DecidableEq, Repr

def isRB : Row → Bool
  | .RBR | .RBM => true
  | _ => false

def isD : Row → Bool
  | .DH | .DM => true
  | _ => false

inductive Tag where
  | none | one | two
  deriving DecidableEq, Repr

def tag (grand parent curr : Row) : Tag :=
  if isRB curr then
    if parent = .HBR then .one
    else if grand = .HBR ∧ parent = .RBR then .two else .none
  else .none

theorem tag_one_iff (g p c : Row) :
    tag g p c = .one ↔ isRB c = true ∧ p = .HBR := by
  unfold tag
  split
  · split
    · simp_all
    · split <;> simp_all
  · simp_all

theorem tag_two_iff (g p c : Row) :
    tag g p c = .two ↔ isRB c = true ∧ g = .HBR ∧ p = .RBR := by
  unfold tag
  split
  · split
    · simp_all
    · simp_all
  · simp_all

/-- The exact overlap of a_{j-1}, used as u at j and as c at j+1. -/
theorem next_two_iff (grand parent curr next : Row) :
    tag parent curr next = .two ↔
      tag grand parent curr = .one ∧ curr = .RBR ∧ isRB next = true := by
  rw [tag_two_iff,tag_one_iff]
  constructor
  · rintro ⟨hn,hp,hc⟩
    exact ⟨⟨by simp [hc,isRB],hp⟩,hc,hn⟩
  · rintro ⟨⟨_,hp⟩,hc,hn⟩
    exact ⟨hn,hp,hc⟩

/-- A tag-2 u never overlaps a later c. -/
theorem second_tag_u_private (grand parent curr next : Row)
    (h : tag grand parent curr = .two) : tag parent curr next ≠ .two := by
  intro hnext
  have h1 := (next_two_iff grand parent curr next).1 hnext
  rw [h] at h1
  exact Tag.noConfusion h1.1

/-- A D parent cannot activate any adjustment. -/
theorem D_not_parent (g p c : Row) (hd : isD p = true) :
    tag g p c = .none := by
  have h1 : p ≠ .HBR := by intro h; simp [h,isD] at hd
  have h2 : p ≠ .RBR := by intro h; simp [h,isD] at hd
  simp [tag,h1,h2,ite_self]

/-- Tag-2's grandparent cannot be D. -/
theorem D_not_tag2_grandparent (g p c : Row) (hd : isD g = true) :
    tag g p c ≠ .two := by
  intro h
  have he := (tag_two_iff _ _ _).1 h
  simp [he.2.1,isD] at hd

/-- D's own orientation cannot activate any adjustment predicate. -/
theorem D_not_current (g p c : Row) (hd : isD c = true) :
    tag g p c = .none := by
  have h : isRB c = false := by cases c <;> simp_all [isRB,isD]
  simp [tag,h]

-- Lu's substitution at a deepest active reading.
abbrev F := ZMod 3

def uValue (sig sp a δ : F) : F := sig * (sp-a*δ)
def vValue (sig sg b δ : F) : F := sig * (sg-b*δ)
def cValue (sig a : F) : F := -sig*a

theorem parent_substitution (sig sp a δ r : F)
    (hs : sig * sig = 1) :
    sig*r+a*δ = sp ↔ r=uValue sig sp a δ := by
  constructor
  · intro he
    unfold uValue
    linear_combination sig*he-r*hs
  · intro he
    unfold uValue at he
    linear_combination sig*he+(sp-a*δ)*hs

theorem grandparent_substitution (sig sg a b δ r h : F)
    (hs : sig * sig = 1) :
    sig*h+a*r+b*δ = sg ↔ h = vValue sig sg b δ + cValue sig a*r := by
  constructor
  · intro he
    unfold vValue cValue
    linear_combination sig*he - h*hs
  · intro he
    unfold vValue cValue at he
    linear_combination sig*he + (sg-a*r-b*δ)*hs

/-- The private parent coefficient gives a uniform ternary u, even after
the signs and the nonzero deepest reading are fixed. -/
theorem private_u_bijective (sig sp δ : F) (hs : sig ≠ 0) (hd : δ ≠ 0) :
    Function.Bijective (fun a => uValue sig sp a δ) := by
  constructor
  · intro x y h
    unfold uValue at h
    have h1 : sp-x*δ = sp-y*δ := mul_left_cancel₀ hs h
    have h2 : x*δ = y*δ := by linear_combination -h1
    exact mul_right_cancel₀ hd h2
  · intro u
    refine ⟨(sp-u/sig)/δ, ?_⟩
    unfold uValue
    field_simp
    ring

/-- Same affine law for v, a function only of the distinct b coefficient. -/
theorem private_v_bijective (sig sg δ : F) (hs : sig ≠ 0) (hd : δ ≠ 0) :
    Function.Bijective (fun b => vValue sig sg b δ) :=
  private_u_bijective sig sg δ hs hd

/-- Slope c is a bijective map of the shared a coefficient when the sign
is fixed. -/
theorem slope_bijective (sig : F) (hs : sig ≠ 0) :
    Function.Bijective (fun a => cValue sig a) := by
  constructor
  · intro x y h
    exact mul_left_cancel₀ (neg_ne_zero.mpr hs) h
  · intro c
    refine ⟨c/(-sig),?_⟩
    unfold cValue
    field_simp

/-- Lu's two exceptional columns are jointly uniform. -/
theorem two_column_bijection (r₁ r₂ : F) (h : r₁ ≠ r₂) :
    Function.Bijective (fun z : F × F => (z.1+z.2*r₁,z.1+z.2*r₂)) := by
  constructor
  · intro x y he
    have h1 : x.1+x.2*r₁ = y.1+y.2*r₁ := congrArg Prod.fst he
    have h2 : x.1+x.2*r₂ = y.1+y.2*r₂ := congrArg Prod.snd he
    have hd : r₁-r₂ ≠ 0 := sub_ne_zero.mpr h
    have h3 : (x.2-y.2)*(r₁-r₂)=0 := by linear_combination h1-h2
    have h4 : x.2=y.2 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hd)
    rw [h4] at h1
    exact Prod.ext (add_right_cancel h1) h4
  · intro z
    let c : F := (z.1-z.2)/(r₁-r₂)
    refine ⟨(z.1-c*r₁,c),?_⟩
    apply Prod.ext
    · simp
    · dsimp [c]
      field_simp
      ring

#print axioms next_two_iff
#print axioms second_tag_u_private
#print axioms D_not_parent
#print axioms D_not_tag2_grandparent
#print axioms D_not_current
#print axioms parent_substitution
#print axioms grandparent_substitution
#print axioms private_u_bijective
#print axioms private_v_bijective
#print axioms slope_bijective
#print axioms two_column_bijection

end LuBridge
