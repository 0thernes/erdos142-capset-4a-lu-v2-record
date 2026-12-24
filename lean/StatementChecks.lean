import CapSet4aRecord
import MomentTangent
import DiscountErratum

/- The proof terms below must inhabit these types. The expected numerical
   statements use fixed literals, independently of the source definitions. -/
open CapSet4aRecord

example : layoutPairs = [(57, 2319), (85, 2313), (107, 2310), (141, 2307),
                         (182, 2305), (250, 2303), (639, 2301), (3327, 2300)] := rfl

example (j B : Nat) : layoutSum j B =
    (let n := j * (B-1)
     (B - n % B) * (n / B) + n % B * (n / B + 1)) := rfl

example (j B : Nat) : validLayout j B =
    (let m := j * (B-1) / B
     let h := j * (B-1) % B
     (0 < h) && (h < B) && (1 ≤ m) && (m + 1 ≤ j) && (41 ≤ j) && (5 ≤ B) &&
       (layoutSum j B == j * (B - 1))) := rfl

example : layoutPairs.all (fun p => validLayout p.1 p.2) = true :=
  all_eight_layouts_valid

example : ∀ B h m : Nat, 1 ≤ h → h < B →
    (B - h) * (m ^ (B - h - 1) * (m + 1) ^ h) +
    h * (m ^ (B - h) * (m + 1) ^ (h - 1)) =
    m ^ (B - h - 1) * (m + 1) ^ (h - 1) * ((B - h) * (m + 1) + h * m) :=
  balanced_hole_count_identity

example : 1115216037261 * 40000000 < 89217293 * 500000000000 :=
  below_rejected_tir2026_4a_v2_trial
example : 1115216037261 * 10000000000 > 22304314751 * 500000000000 :=
  beats_don2026_4a_v1
example : 1115216037261 * 100000000000 > 223043147368 * 500000000000 :=
  beats_d3lefts_pr1122
example : 1115216037261 * 1000000000 > 2230431461 * 500000000000 :=
  beats_lu_arxiv_v2
example : 1115216037261 * 10000000000 > 22297163408 * 500000000000 :=
  beats_merged_tir2026
example : 802195322094907251 * 34359738368 > 25089125255 * 1098612288668109692 :=
  gamma_strictly_below_log3_z
example : 28877351109329704298 + 1680486090123582 > 36 * 802195322094907252 :=
  final_rate_margin_positive
example : 25000 < 26181 ∧ 26181 < 50000 :=
  markov_tilt_valid

-- Check the recurrence as an identity in arbitrary variables. Looking only
-- at two successful evaluations would not detect a constant true predicate.
example : oddProduct 0 = 1 := rfl
example (k : Nat) : oddProduct (k+1) = oddProduct k * (2*k+1) := rfl
example (a b : Nat) : seriesNumerator a b 0 = 0 := rfl
example (a b k : Nat) : seriesNumerator a b (k+1) =
    seriesNumerator a b k * b^2 * (2*k+1) + 2 * a^(2*k+1) * b * oddProduct k := rfl

example (a b lower upper : Nat) : gridTest a b lower upper =
    (let num := seriesNumerator a b 75
     let den := b^150 * oddProduct 75
     let tailNum := 2 * a^151 * b^2
     let tailDen := 151 * b^151 * (b^2 - a^2)
     decide (0 < a ∧ a < b ∧ 0 < den ∧ 0 < tailDen ∧ upper = lower + 1 ∧
       lower * den ≤ 1000000000000000000 * num ∧
       1000000000000000000 * (num * tailDen + tailNum * den) < upper * den * tailDen)) := rfl

example : gridTest 615216037261 1615216037261 802195322094907251 802195322094907252 = true :=
  target_log_grid
example : gridTest 1 2 1098612288668109691 1098612288668109692 = true :=
  three_log_grid
example : 802195322094907251 * 34359738368 =
    25089125255 * 1098612288668109692 + 70138081622918634908 ∧
    28877351109329704298 + 1680486090123582 = 36 * 802195322094907252 + 3166808 :=
  both_integer_slacks

example (a b c d e f g h i : Nat) (ha : a < 32) (hd : d < 32) (hg : g < 32) :
    TripleCrown.min3 (TripleCrown.pack a b c % 32) (TripleCrown.pack d e f % 32)
      (TripleCrown.pack g h i % 32) = TripleCrown.min3 a d g :=
  TripleCrown.corrected_generic a b c d e f g h i ha hd hg

example : TripleCrown.trueMin TripleCrown.badClauses = 0 ∧
    TripleCrown.wrongMin TripleCrown.badClauses = 1 ∧
    TripleCrown.fixedMin TripleCrown.badClauses = 0 :=
  TripleCrown.discount_extraction_counterexample

example (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : Nat) :
    0 ≤ a^(m+1) + (m : Int)*b^(m+1) - ((m+1 : Nat) : Int)*a*b^m :=
  MomentTangent.monomial_tangent a b ha hb m

example (a b : Int) (c : Nat → Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ m, 0 ≤ c m) (d : Nat) :
    0 ≤ MomentTangent.weightedGap a b c d :=
  MomentTangent.weighted_tangent a b c ha hb hc d

example : MomentTangent.weightedGap 3 1 (fun m => if m = 1 then -1 else 0) 2 < 0 :=
  MomentTangent.negative_coefficient_control

example (a b c : Nat) (h : a < 32) : TripleCrown.pack a b c % 32 = a :=
  TripleCrown.unpack_low a b c h

example :
    (TripleCrown.cnt TripleCrown.badClauses 0 0, TripleCrown.cnt TripleCrown.badClauses 0 1,
      TripleCrown.cnt TripleCrown.badClauses 0 2) = (0,2,2) ∧
    (TripleCrown.cnt TripleCrown.badClauses 1 0, TripleCrown.cnt TripleCrown.badClauses 1 1,
      TripleCrown.cnt TripleCrown.badClauses 1 2) = (1,1,2) ∧
    (TripleCrown.cnt TripleCrown.badClauses 2 0, TripleCrown.cnt TripleCrown.badClauses 2 1,
      TripleCrown.cnt TripleCrown.badClauses 2 2) = (0,2,2) :=
  TripleCrown.reachable_failure_table
