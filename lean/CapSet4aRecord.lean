/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Integer comparisons for the trial base 2.2304314751 in a ternary cap-set rate test.
Lean checks eight layouts, a hole-count identity, comparisons with fixed
numerical inputs, two scaled inequalities, two rational enclosures and a range for the tilt numerator.
The analytic series argument and the construction-level rate bounds are external.
See check_inputs.py, verify_4a_record.py --full --controls and paper/Margins.pdf.
The construction relies on ZeHua Lu, arXiv:2611.30110v2.
-/

namespace CapSet4aRecord

def SCALE : Nat := 1000000000000000000  -- 10^18
def THETA_NUM : Nat := 200712935147
def THETA_DEN : Nat := 274877906944     -- 2^38

def Z_TARGET_NUM : Nat := 22304314751
def Z_TARGET_DEN : Nat := 10000000000

def Z_D3LEFTS_NUM : Nat := 223043147368
def Z_D3LEFTS_DEN : Nat := 100000000000

def Z_LU_V2_NUM : Nat := 2230431461
def Z_LU_V2_DEN : Nat := 1000000000

def Z_TIR_NUM : Nat := 22297163408
def Z_TIR_DEN : Nat := 10000000000

-- Scaled inputs at 10^18. See check_inputs.py and the full packet replay.
def G_CERT_NUM : Nat := 1691898533916425
def G_D3LEFTS_NUM : Nat := 1691875711468436
def L_LO_NUM : Nat := 28877330022092722317
def LNZ_LO_NUM : Nat := 802195053347839186
def LNZ_HI_NUM : Nat := 802195053347839187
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

/-- All 8 mix-length balanced layouts used in the 2.2304314751* refinement. -/
def layoutPairs : List (Nat × Nat) :=
  [(57, 2319), (85, 2313), (107, 2310), (141, 2307),
   (182, 2305), (250, 2303), (639, 2301), (4528, 2300)]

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

/-- Rational comparison with d3lefts PR #1122 (2.23043147368*). -/
theorem beats_d3lefts_pr1122 :
    Z_TARGET_NUM * Z_D3LEFTS_DEN > Z_D3LEFTS_NUM * Z_TARGET_DEN := by
  decide

/-- Rational comparison with ZeHua Lu arXiv:2611.30110v2 (2.230431461). -/
theorem beats_lu_arxiv_v2 :
    Z_TARGET_NUM * Z_LU_V2_DEN > Z_LU_V2_NUM * Z_TARGET_DEN := by
  decide

/-- Rational comparison with merged teorth/optimizationproblems [Tir2026-4a] (2.2297163408*). -/
theorem beats_merged_tir2026 :
    Z_TARGET_NUM * Z_TIR_DEN > Z_TIR_NUM * Z_TARGET_DEN := by
  decide

/-- Packet input comparison with d3lefts (0.001691898533916425 > 0.001691875711468436). -/
theorem packet_gain_beats_d3lefts :
    G_CERT_NUM > G_D3LEFTS_NUM := by
  decide

/-- Integer test for the quotient exponent, given external logarithm enclosures. -/
theorem gamma_strictly_below_log3_z :
    LNZ_LO_NUM * THETA_DEN > THETA_NUM * LN3_HI_NUM := by
  decide

/-- Exact integer positivity of the final rate inequality margin:
    L_lo + G_cert - 36 * ln_hi(2.2304314751) > 0 (at 10^18 precision). -/
theorem final_rate_margin_positive :
    L_LO_NUM + G_CERT_NUM > 36 * LNZ_HI_NUM := by
  decide

/-- The tilt numerator lies strictly between 10000 and 20000. -/
theorem markov_tilt_valid : 10000 < 10471 ∧ 10471 < 20000 := by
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
    LNZ_LO_NUM * THETA_DEN = THETA_NUM * LN3_HI_NUM + 177944911815306562860 ∧
    L_LO_NUM + G_CERT_NUM = 36 * LNZ_HI_NUM + 104428010 := by
  decide

end CapSet4aRecord
