# Corrected ternary cap-set rate test at 2.230432074522 (v3.0.0)

**Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), independent researcher)

**Important correction.** This release supersedes the numerical candidate in v2.0.0. The packed-row discount routine selected the first numerically sorted row's low entry, which is not necessarily the minimum of all nine readings. The prior claimed finite margin at 2.230432347 is invalid as a certificate. The defect does not disprove an asymptotic inequality about cap sets. Historical tags and source history are retained. See the [erratum](ERRATUM.md), [paper](paper/Margins.pdf), [source](paper/Margins.tex), and [independent regression](test_discount_minimum.py).

The corrected complete 222,533-histogram calculation at packet width 207, exact discount depth 15, moment order 9 and dyadic exponent 25089125255/34359738368 establishes the exact finite numerical lower margin **3166808 / 10^18 > 0** after outward rounding at the trial base **2.230432074522**. Its conditional application to the ternary cap-set constant relies on [ZeHua Lu, arXiv:2611.30110v2](https://arxiv.org/abs/2611.30110v2), and on the source-aligned substitutions in the construction and analytic transfer. We do not assert a complete Lean proof of that implication, peer review, a settled world record, or a solution to [Erdős problem 142](https://www.erdosproblems.com/142).

## Later source-based review supplement (24 December 2026)

A separate variance-enhanced computational candidate at **2.230432363468** is documented in [the review supplement](research/variance-4a/README.md), with a [three-page review paper](research/variance-4a/4a-review.pdf), independent replays and a written construction/rate interface. This is a starred, source-dependent review candidate, not a change to the corrected v3.0.0 finite release or its erratum, and not an end-to-end Lean theorem or independently accepted record.

## Reproduce

Use Python 3.12+ and Lean 4.36.0 (no Mathlib), from this directory.

~~~sh
python3 -I -B check_release.py
python3 -I -B test_discount_minimum.py
python3 -I -B verify_4a_record.py --full --controls
python3 -I -B check_lean.py
python3 -I -B check_inputs.py
~~~

The full packet replay recomputes all histograms. Omitting the --full flag uses the supplied corrected lower bound for G and performs no histogram evaluation. On GNU systems use sha256sum --strict -c CHECKSUMS.sha256. The paper can be typeset with tectonic paper/Margins.tex.

| Exact check | Expected observation |
|---|---:|
| Histogram count | 222,533 |
| Covered mass, floor at scale 10^18 | 999999988521751086 |
| Corrected packet return, floor at scale 10^18 | 1680486090123582 |
| L, floor at scale 10^18 | 28877351109329704298 |
| Outward rate slack at scale 10^18 | 3166808 |
| Quotient-exponent integer slack | 70138081622918634908 |
| Next trial 2.230432074523 | Negative lower-margin test (not an upper bound) |
| Physical and tuple/packed regression | All counts agree after correction; old extraction demonstrably overstates |
| Lean audit | Twenty declarations with only standard axioms, exact proof statements checked |

The finite rate calculation retains Lu's verbatim tables.json (SHA-256
d16da24a2cca4162cc6371b3d47009007a584d21e3bf7f8b7e1f9d9999afee8f),
187 stars, 400 edges and 23 extra mixed pairs. It builds on Nakul
Tiruviluamala's higher-moment convex-tangent refinement (credited in the
paper and erratum). The thirteen original-style integer checks
now use corrected inputs; additionally, two universal tangent proofs,
a negative-weight control, two packing lemmas, and two exact reachable
counterexample checks are included. Lean does not certify the full
histogram enumeration or the full asymptotic construction.

## Comparisons and scope

The repaired trial exceeds the earlier merged Donahue starred entry
2.2304314751 by 0.000000599422, and Lu's 2.230431461 by
0.000000613522. It is below both the previous unsupported v2.0.0
trial and the published starred Tiruviluamala trial 2.2304323250,
whose pinned verifier had the same extraction defect. Consult the
[current Table 4a](https://github.com/teorth/optimizationproblems/blob/main/constants/4a.md)
for maintained standings. These comparisons are rational comparisons,
not certifications of those external mathematical statements.

Prepared with AI assistance under human direction. Please cite Lu,
Tiruviluamala's higher-moment refinement, and this exact corrected version.
