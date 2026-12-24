import CapacityGrowth
import OuterAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace PinnedCapTransfer

open CapAssembly

/-- Fixed-height finite-cap transfer. The loss epsilon is supplied by the
finite-record existence/selection argument, and C is the bounded per-chain
endpoint loss, independent of height. Actual Mathlib 3AP-free witnesses are
required, not an asserted cap size or formal oracle. -/
def FiniteAssembly (L : ℝ → ℝ) (G : ℝ) : Prop :=
  ∀ lam : ℝ, 1<lam → lam<capacity → lam<(OuterAssembly.z:ℝ) →
    ∃ C : ℝ, ∀ h : ℕ, 4≤h → ∀ ε : ℝ, 0<ε →
      ∃ N : ℕ, 0<N ∧
        ∃ A : Finset (Fin (N*(36*h+7)) → F),
          A.Nonempty ∧ ThreeAPFree (A : Set (Fin (N*(36*h+7)) → F)) ∧
          Real.log (A.card:ℝ) ≥ (N:ℝ)*
            ((h:ℝ)*L lam+((h:ℝ)-4)*G+(h:ℝ)*Real.log (lam/(OuterAssembly.z:ℝ))-C-ε)

/-- First component: every nonempty actual cap has log cardinality at most
its dimension times log(actual supremum cap-root capacity). -/
theorem cap_log_upper (n : ℕ) (hn : 0<n)
    (A : Finset (Fin n → F)) (hA : ThreeAPFree (A : Set (Fin n → F)))
    (hp : A.Nonempty) :
    Real.log (A.card:ℝ) ≤ (n:ℝ)*Real.log capacity := by
  classical
  have hc : A.card≤capCount n := hA.le_addRothNumber (Finset.subset_univ _)
  have hcr : (A.card:ℝ)≤(capCount n:ℝ) := by exact_mod_cast hc
  have hpos : 0<(A.card:ℝ) := by exact_mod_cast hp.card_pos
  have h := Real.log_le_log hpos (hcr.trans (capacity_upper n hn))
  rwa [Real.log_pow] at h

/-- Source order of limits: first arbitrary epsilon at fixed h, then
unbounded h. Explicit first/final boundary loss becomes O(1/h). -/
theorem outer_from_finite_caps (L : ℝ → ℝ) (G : ℝ) (hex : FiniteAssembly L G) :
    ∀ lam : ℝ, 1<lam → lam<capacity → lam<(OuterAssembly.z:ℝ) →
      36*Real.log capacity ≥ L lam+G+Real.log (lam/(OuterAssembly.z:ℝ)) := by
  intro lam hl hc hz
  obtain ⟨C,hC⟩ := hex lam hl hc hz
  apply OuterAssembly.height_limit (C:=C)
  intro h hh
  apply OuterAssembly.finite_error_limit
  intro ε he
  obtain ⟨N,hN,A,hAn,hA,hcard⟩ := hC h hh ε he
  have hn : 0<N*(36*h+7) := Nat.mul_pos hN (by omega)
  have hupper := cap_log_upper (N*(36*h+7)) hn A hA hAn
  have hm := hcard.trans hupper
  push_cast at hm
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  by_contra! hbad
  have hbad' := mul_lt_mul_of_pos_left hbad hNp
  nlinarith

/-- Exact strongest corrected numerical endpoint using the actual cap capacity.
Remaining source-fidelity boundary is precisely FiniteAssembly (actual
retained cap existence with the source rates) and the stated loss/L/G
bounds. The final algebra, real logs and limiting transfers are checked. -/
theorem pinned_capset_lower (L : ℝ → ℝ) (G : ℝ) (hex : FiniteAssembly L G)
    (loss : ∀ lam,1<lam → lam≤(OuterAssembly.z:ℝ) →
      L lam≥L (OuterAssembly.z:ℝ)+14*Real.log (lam/(OuterAssembly.z:ℝ)))
    (hL : (OuterAssembly.Lfloor:ℝ)≤L (OuterAssembly.z:ℝ))
    (hG : (OuterAssembly.Gfloor:ℝ)≤G) :
    (2230432363468/1000000000000:ℝ)<capacity := by
  have hΛ : 1<capacity := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) capacity_ge_two
  have h := OuterAssembly.pinned_trial_bootstrap capacity L G hΛ
    (outer_from_finite_caps L G hex) loss hL hG
  simpa only [OuterAssembly.z,Rat.cast_div,Rat.cast_ofNat] using h

#print axioms cap_log_upper
#print axioms outer_from_finite_caps
#print axioms pinned_capset_lower

end PinnedCapTransfer
