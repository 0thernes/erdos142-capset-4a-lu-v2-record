import CapSet4aRecord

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

example : 2230432347 * 40000000 > 89217293 * 1000000000 :=
  beats_tir2026_4a_v2
example : 2230432347 * 10000000000 > 22304314751 * 1000000000 :=
  beats_don2026_4a_v1
example : 2230432347 * 100000000000 > 223043147368 * 1000000000 :=
  beats_d3lefts_pr1122
example : 2230432347 * 1000000000 > 2230431461 * 1000000000 :=
  beats_lu_arxiv_v2
example : 2230432347 * 10000000000 > 22297163408 * 1000000000 :=
  beats_merged_tir2026
example : 802195444258673846 * 68719476736 > 50178258279 * 1098612288668109692 :=
  gamma_strictly_below_log3_z
example : 28877351118834314899 + 1684883248924785 > 36 * 802195444258673847 :=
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

example : gridTest 1230432347 3230432347 802195444258673846 802195444258673847 = true :=
  target_log_grid
example : gridTest 1 2 1098612288668109691 1098612288668109692 = true :=
  three_log_grid
example : 802195444258673846 * 68719476736 =
    50178258279 * 1098612288668109692 + 187409090529506588 ∧
    28877351118834314899 + 1684883248924785 = 36 * 802195444258673847 + 8770981192 :=
  both_integer_slacks
