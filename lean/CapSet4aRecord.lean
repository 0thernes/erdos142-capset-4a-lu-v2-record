/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Integer comparisons for the trial base 2.230432074522 in a ternary cap-set rate test (v3.0.0).
Lean checks eight balanced layouts, a universal hole-count identity, fixed rational
comparisons (including against [Tir2026-4a-v2] 2.2304323250 and v1.1.0 2.2304314751),
two scaled inequalities, two rational log enclosures, and a range for the tilt numerator.
The analytic series argument and construction-level rate bounds are external.
See check_inputs.py, verify_4a_record.py --full --controls and paper/Margins.pdf.
The construction relies on ZeHua Lu (arXiv:2611.30110v2) and builds on Nakul Tiruviluamala's
higher-moment convex-tangent framework ([Tir2026-4a-v2]).
-/

namespace CapSet4aRecord

def SCALE : Nat := 1000000000000000000  -- 10^18
def THETA_NUM : Nat := 25089125255
def THETA_DEN : Nat := 34359738368      -- 2^35

def Z_TARGET_NUM : Nat := 1115216037261
def Z_TARGET_DEN : Nat := 500000000000

def Z_TIR_V2_NUM : Nat := 89217293
def Z_TIR_V2_DEN : Nat := 40000000

def Z_DON_V1_NUM : Nat := 22304314751
def Z_DON_V1_DEN : Nat := 10000000000

def Z_D3LEFTS_NUM : Nat := 223043147368
def Z_D3LEFTS_DEN : Nat := 100000000000

def Z_LU_V2_NUM : Nat := 2230431461
def Z_LU_V2_DEN : Nat := 1000000000

def Z_TIR_NUM : Nat := 22297163408
def Z_TIR_DEN : Nat := 10000000000

-- Scaled inputs at 10^18. See check_inputs.py and the full K_mom=9, n_cap=15 packet replay.
def G_CERT_NUM : Nat := 1680486090123582
def L_LO_NUM : Nat := 28877351109329704298
def LNZ_LO_NUM : Nat := 802195322094907251
def LNZ_HI_NUM : Nat := 802195322094907252
def LN3_HI_NUM : Nat := 1098612288668109692

/-- Balanced hole-layout sum check: B blocks of lengths floor((j*(B-1)+i)/B) sum to j*(B-1). -/
def layoutSum (j B : Nat) : Nat :=
  let m := (j * (B - 1)) / B
  let h := (j * (B - 1)) % B
  (B - h) * m + h * (m + 1)

/-- Exact balanced-layout validity predicate for (j, B). -/
def validLayout (j B : Nat) : Bool :=
  let m := (j * (B - 1)) / B
  let h := (j * (B - 1)) % B
  (0 < h) && (h < B) && (1 ≤ m) && (m + 1 ≤ j) && (41 ≤ j) && (5 ≤ B) &&
    (layoutSum j B == j * (B - 1))

/-- All 8 mix-length balanced layouts used in the 2.230432074522 refinement. -/
def layoutPairs : List (Nat × Nat) :=
  [(57, 2319), (85, 2313), (107, 2310), (141, 2307),
   (182, 2305), (250, 2303), (639, 2301), (3327, 2300)]

theorem all_eight_layouts_valid :
    layoutPairs.all (fun p => validLayout p.1 p.2) = true := by
  decide

/-- General algebraic identity: for every natural m and 1 ≤ h < B,
    sum of products omitting one block in a (B-h, h)-split of (m, m+1) equals
    m^(B-h-1) * (m+1)^(h-1) * ((B-h)*(m+1) + h*m). -/
theorem balanced_hole_count_identity (B h m : Nat) (h1 : 1 ≤ h) (h2 : h < B) :
    (B - h) * (m ^ (B - h - 1) * (m + 1) ^ h) +
    h * (m ^ (B - h) * (m + 1) ^ (h - 1)) =
    m ^ (B - h - 1) * (m + 1) ^ (h - 1) * ((B - h) * (m + 1) + h * m) := by
  have hB : m ^ (B - h) = m ^ (B - h - 1) * m := by
    calc m ^ (B - h) = m ^ ((B - h - 1) + 1) := by congr 1; omega
      _ = m ^ (B - h - 1) * m := Nat.pow_succ _ _
  have hh : (m + 1) ^ h = (m + 1) ^ (h - 1) * (m + 1) := by
    calc (m + 1) ^ h = (m + 1) ^ ((h - 1) + 1) := by congr 1; omega
      _ = (m + 1) ^ (h - 1) * (m + 1) := Nat.pow_succ _ _
  rw [hB, hh]
  have t1 : (B - h) * (m ^ (B - h - 1) * ((m + 1) ^ (h - 1) * (m + 1))) =
      m ^ (B - h - 1) * (m + 1) ^ (h - 1) * ((B - h) * (m + 1)) := by
    ac_rfl
  have t2 : h * (m ^ (B - h - 1) * m * (m + 1) ^ (h - 1)) =
      m ^ (B - h - 1) * (m + 1) ^ (h - 1) * (h * m) := by
    ac_rfl
  rw [t1, t2, ← Nat.mul_add]

/-- Comparison with the unsupported [Tir2026-4a-v2] numerical trial (89217293/40000000 = 2.2304323250*). -/
theorem below_rejected_tir2026_4a_v2_trial :
    Z_TARGET_NUM * Z_TIR_V2_DEN < Z_TIR_V2_NUM * Z_TARGET_DEN := by
  decide

/-- Rational comparison with our v1.1.0 release (2.2304314751*). -/
theorem beats_don2026_4a_v1 :
    Z_TARGET_NUM * Z_DON_V1_DEN > Z_DON_V1_NUM * Z_TARGET_DEN := by
  decide

/-- Rational comparison with d3lefts PR #1122 (2.23043147368*). -/
theorem beats_d3lefts_pr1122 :
    Z_TARGET_NUM * Z_D3LEFTS_DEN > Z_D3LEFTS_NUM * Z_TARGET_DEN := by
  decide

/-- Rational comparison with ZeHua Lu arXiv:2611.30110v2 (2.230431461). -/
theorem beats_lu_arxiv_v2 :
    Z_TARGET_NUM * Z_LU_V2_DEN > Z_LU_V2_NUM * Z_TARGET_DEN := by
  decide

/-- Rational comparison with earlier merged [Tir2026-4a] (2.2297163408*). -/
theorem beats_merged_tir2026 :
    Z_TARGET_NUM * Z_TIR_DEN > Z_TIR_NUM * Z_TARGET_DEN := by
  decide

/-- Integer test for the quotient exponent, given external logarithm enclosures. -/
theorem gamma_strictly_below_log3_z :
    LNZ_LO_NUM * THETA_DEN > THETA_NUM * LN3_HI_NUM := by
  decide

/-- Exact integer positivity of the final rate inequality margin:
    L_lo + G_cert - 36 * ln_hi(2.230432074522) > 0 (at 10^18 precision). -/
theorem final_rate_margin_positive :
    L_LO_NUM + G_CERT_NUM > 36 * LNZ_HI_NUM := by
  decide

/-- The tilt numerator lies strictly between 25000 and 50000 (1 < 26181/25000 < 2). -/
theorem markov_tilt_valid : 25000 < 26181 ∧ 26181 < 50000 := by
  decide

/-- Product of the first k positive odd integers. -/
def oddProduct : Nat → Nat
  | 0 => 1
  | k+1 => oddProduct k * (2*k+1)

/-- Numerator of the k-term sum at u = a/b.
    The common denominator is b^(2*k) times oddProduct k. -/
def seriesNumerator (a b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => seriesNumerator a b k * b^2 * (2*k+1) +
           2 * a^(2*k+1) * b * oddProduct k

/-- Cross-multiply the partial sum and the geometric tail, without division.
    Real logarithms and validity of the analytic tail estimate are separate. -/
def gridTest (a b low high : Nat) : Bool :=
  let n := seriesNumerator a b 75
  let d := b^150 * oddProduct 75
  let t := 2 * a^151 * b^2
  let v := 151 * b^151 * (b^2 - a^2)
  decide (0 < a ∧ a < b ∧ 0 < d ∧ 0 < v ∧ high = low + 1 ∧
          low * d ≤ SCALE * n ∧ SCALE * (n * v + t * d) < high * d * v)

set_option maxRecDepth 4096 in
theorem target_log_grid :
    gridTest (Z_TARGET_NUM - Z_TARGET_DEN) (Z_TARGET_NUM + Z_TARGET_DEN)
      LNZ_LO_NUM LNZ_HI_NUM = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem three_log_grid :
    gridTest 1 2 1098612288668109691 LN3_HI_NUM = true := by
  decide +kernel

/-- Exact additive differences avoid the truncation convention of Nat.sub. -/
theorem both_integer_slacks :
    LNZ_LO_NUM * THETA_DEN = THETA_NUM * LN3_HI_NUM + 70138081622918634908 ∧
    L_LO_NUM + G_CERT_NUM = 36 * LNZ_HI_NUM + 3166808 := by
  decide

end CapSet4aRecord
