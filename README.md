# Ternary cap sets at the trial base 2.2304314751

**Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, WA, USA)

[Verification note](paper/Margins.pdf) · [LaTeX](paper/Margins.tex) · [Integer comparisons in Lean](lean/CapSet4aRecord.lean) · [Finite calculation](verify_4a_record.py) · [License](LICENSE)

**What is checked.** The rate test has a positive lower margin of at least $104428010/10^{18}$ after rounding the logarithms outwards. The trial parameters refine a construction of [ZeHua Lu, arXiv:2611.30110v2](https://arxiv.org/abs/2611.30110v2). Application to the growth constant of caps in $\mathbb F_3^n$ requires the construction and the validity of the parameter substitutions in it. This unrefereed study leaves that implication open to independent review. The asymptotic formula for progression-free subsets of integer intervals in [Erdős problem 142](https://www.erdosproblems.com/142) remains open.

## Reproduce the result

Use Python 3.12 with its standard library, and Lean 4.36.0 through elan. Start in this directory. The Lean library has no Mathlib dependency.

~~~sh
python3 -I -B verify_4a_record.py --full --controls
python3 -I -B check_lean.py
python3 -I -B check_inputs.py
~~~

The first command verifies the table digest and recomputes the packet bound. Omitting <code>--full</code> substitutes the lower estimate for $G$ and performs **zero** histogram evaluations. The verifier refuses optimized Python because optimization disables its assertions. Decimal root guesses are bounded by exact rational comparisons. Floating-point summaries are for display. On systems with GNU coreutils, run <code>sha256sum -c CHECKSUMS.sha256</code> on a clean checkout. Use <code>tectonic paper/Margins.tex</code> to re-typeset the note.

| Check | Expected observation | What would invalidate the check |
|---|---|---|
| Full packet computation | 1,108,665 histograms and $G\ge1691898533916425/10^{18}$ | A different count, invalid table digest or smaller return |
| Rate calculation | $\lfloor 10^{18}L_{\rm calc}\rfloor=28877330022092722317$ | Nonpositive margin or disagreement with the compiled input |
| Lean source replay | Nine named axiom reports in a fresh build | Missing declarations, extra dependencies, warnings or an unsuccessful Lean process |
| [Comparison of inputs](check_inputs.py) | Ten definitional values match the rational calculation | A discrepancy of even one unit on the integer grid |
| Controls | The next trial fails for these parameters. A wrong exponent, digest or layout fails for its specified reason. | Acceptance of a control or rejection for an unrelated reason |

## Scope of the mathematics

The [nine Lean declarations](lean/VerifyAxioms.lean) cover layout validity, a general hole-count identity, four rational comparisons, the scaled exponent and rate inequalities, and the two integer comparisons for the selected tilt. The identity uses propositional extensionality and quotient soundness. The other eight declarations report no axioms.

The [clean replay](check_lean.py) tests the complete list of dependencies and rejection of a missing declaration. The [input comparison](check_inputs.py) uses a rational power series with a geometric tail for the two logarithms. It generates and compiles ten equalities against the source definitions, then changes one value by one and checks the diagnostic. It shares the rate calculation with the finite verifier. Lean alone does not derive the packet bound, the logarithm inequalities or the full construction.

The [original table](tables.json) has SHA-256
<code>d16da24a2cca4162cc6371b3d47009007a584d21e3bf7f8b7e1f9d9999afee8f</code>.
Its decomposition uses 187 stars, 400 edges and 23 mixed pairs. The trial has packet width 205, quotient exponent $200712935147/2^{38}$ and tilt $10471/10000$. The polynomial $\sum_{j=0}^{79}y^j/(j+1)$ has 80 terms and degree **79**. The calculation uses its tangents on the denominator-1000 grid through 0.715. The mixed widths are selected by a local search. No claim of global optimality is made.

## Interpreting the comparisons

| Reference value | Trial base minus that value |
|---|---:|
| Tiruviluamala, 2.2297163408 | 0.0007151343 |
| [Lu v2](https://arxiv.org/abs/2611.30110v2), 2.230431461 | 0.0000000141 |
| [d3lefts, proposal 1122](https://github.com/teorth/optimizationproblems/pull/1122), 2.23043147368 | 0.00000000142 |

These are comparisons with fixed numerical inputs. They establish no priority or current ranking. The failure at 2.2304314752 gives no upper bound for cap sets. Cite [Lu's construction](https://arxiv.org/abs/2611.30110v2) together with the exact revision of this study. The project was prepared with AI assistance under human direction. See the [citation metadata](CITATION.cff).
