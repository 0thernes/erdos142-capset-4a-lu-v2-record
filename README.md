# Ternary cap sets at the trial base 2.2304314751

**Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, WA, USA)

[Verification note](paper/Margins.pdf) · [LaTeX](paper/Margins.tex) · [Integer comparisons in Lean](lean/CapSet4aRecord.lean) · [Finite calculation](verify_4a_record.py) · [License](LICENSE)

**What is checked.** The rate test has a positive lower margin of at least $104428010/10^{18}$ after rounding the logarithms outwards. The trial parameters refine a construction of [ZeHua Lu, arXiv:2611.30110v2](https://arxiv.org/abs/2611.30110v2). Application to the growth constant of caps in $\mathbb F_3^n$ requires the construction and the validity of the parameter substitutions in it. This unrefereed study leaves that implication open to independent review. The asymptotic formula for progression-free subsets of integer intervals in [Erdős problem 142](https://www.erdosproblems.com/142) remains open.

## Reproduce the result

Verification package **1.1.0** includes the revised note (1.1), the table, the Python verifiers, the complete Lean project and the workflow. Earlier tags are retained for reproducibility. This edition supersedes the broad certification wording of v1.0.0. The numerical test and construction-level assumptions are described above.


Use Python 3.12 with its standard library, and Lean 4.36.0 through elan. Start in this directory. The Lean library has no Mathlib dependency.

~~~sh
python3 -I -B check_release.py
python3 -I -B verify_4a_record.py --full --controls
python3 -I -B check_lean.py
python3 -I -B check_inputs.py
~~~

The first command verifies all 20 listed file hashes and checks the agreement of the package versions. The inventory controls reject omissions, duplicates, unexpected paths and conflicting versions. A checksum file distributed with the data supports consistency checks. For provenance, compare with the exact GitHub release commit. The second command verifies the table digest and recomputes the packet bound. Omitting <code>--full</code> substitutes the lower estimate for $G$ and performs **zero** histogram evaluations. The verifier refuses optimized Python because optimization disables its assertions. Decimal root guesses are bounded by exact rational comparisons. Floating-point summaries are for display. On systems with GNU coreutils, run <code>sha256sum -c CHECKSUMS.sha256</code> on a clean checkout. Use <code>tectonic paper/Margins.tex</code> to re-typeset the note.

| Check | Expected observation | What would invalidate the check |
|---|---|---|
| Full packet computation | 1,108,665 histograms and $G\ge1691898533916425/10^{18}$ | A different count, invalid table digest or smaller return |
| Rate calculation | $\lfloor 10^{18}L_{\rm calc}\rfloor=28877330022092722317$ | Nonpositive margin or disagreement with the compiled input |
| Lean source replay | Twelve named axiom reports in a fresh build | Missing declarations, extra dependencies, warnings or an unsuccessful Lean process |
| [Comparison of inputs](check_inputs.py) | Ten definitional values match the rational calculation | A discrepancy of even one unit on the integer grid |
| Controls | The next trial fails for these parameters. A wrong exponent, digest or layout fails for its specified reason. | Acceptance of a control or rejection for an unrelated reason |

## Scope of the mathematics

The [twelve Lean declarations](lean/VerifyAxioms.lean) cover layout validity, a general hole-count identity, four rational comparisons, the scaled exponent and rate inequalities, and the range of the tilt numerator, two finite series enclosures and the exact values of both slacks. The identity uses propositional extensionality and quotient soundness. The other eleven declarations report no axioms.

The [clean replay](check_lean.py) checks the dependencies and rejects a missing declaration. The [statement tests](lean/StatementChecks.lean) require the twelve named proofs to inhabit their intended types. Eight further examples check data and defining equations. Two controls replace the rate theorem by the proposition <code>True</code> and change the strict upper endpoint to a weak inequality, respectively. Both variants compile and preserve all twelve dependency reports. Both fail the statement checks.

The [finite enclosure calculation](lean/CapSet4aRecord.lean) uses natural-number recurrences with a common denominator. It compares each partial sum and its rational tail bound against adjacent integers on the scaled grid. The paper derives the recurrence and justifies the real logarithm bounds. The two exact slacks are $177944911815306562860$ and $104428010$.

The [input comparison](check_inputs.py) uses a rational power series with a geometric tail for the two logarithms. It generates and compiles ten equalities against the source definitions, then changes one value by one and checks the diagnostic. It shares the rate calculation with the finite verifier. The real series argument, packet enumeration and construction are outside this Lean development.

The [original table](tables.json) has SHA-256
<code>d16da24a2cca4162cc6371b3d47009007a584d21e3bf7f8b7e1f9d9999afee8f</code>.
Its decomposition uses 187 stars, 400 edges and 23 mixed pairs. The trial has packet width 205, quotient exponent $200712935147/2^{38}$ and tilt $10471/10000$. The polynomial $\sum_{j=0}^{79}y^j/(j+1)$ has 80 terms and degree **79**. The calculation uses its tangents on the denominator-1000 grid through 0.715. The mixed widths are selected by a local search. No claim of global optimality is made.

## Changes since the first verification note

[Revision 1.0](https://github.com/0thernes/erdos142-capset-4a-lu-v2-record/tree/6bb961d8bb936b89e685528544dfaf999c15b36d) compared inputs and dependency reports. Replacing the rate theorem with <code>True</code> passed both of those checks in an isolated copy. Revision 1.1 adds the mathematical statement tests and the finite series calculation. The numerical claim and the table are unchanged.

## Interpreting the comparisons

| Reference value | Trial base minus that value |
|---|---:|
| Tiruviluamala, 2.2297163408 | 0.0007151343 |
| [Lu v2](https://arxiv.org/abs/2611.30110v2), 2.230431461 | 0.0000000141 |
| [d3lefts, proposal 1122](https://github.com/teorth/optimizationproblems/pull/1122), 2.23043147368 | 0.00000000142 |

These are comparisons with fixed numerical inputs. They establish no priority or current ranking. The failure at 2.2304314752 gives no upper bound for cap sets. Cite [Lu's construction](https://arxiv.org/abs/2611.30110v2) together with the exact revision of this study. The project was prepared with AI assistance under human direction. See the [citation metadata](CITATION.cff).

**Live table note, 21 December 2026.** The current [Tao 4a table](https://github.com/teorth/optimizationproblems/blob/main/constants/4a.md) lists a later starred candidate, Tir2026-4a-v2, at \(> 2.2304323250\). That row is above this study’s trial base \(2.2304314751\). This local note does not re-rank the table and does not treat either starred entry as a refereed world record. Erdős #142 remains open.
