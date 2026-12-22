# Ternary cap sets at the trial base 2.230432347 (v2.0.0)

**Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, WA, USA)

[Verification note](paper/Margins.pdf) · [LaTeX](paper/Margins.tex) · [Integer comparisons in Lean](lean/CapSet4aRecord.lean) · [Finite calculation](verify_4a_record.py) · [License](LICENSE)

**What is checked.** The AST-zero-float rational rate test certifies a positive lower margin of at least $8770981192/10^{18} \approx 8.771\times 10^{-9}$ at the trial base $z = 2.230432347$ after outward rounding of the logarithms. The trial parameters refine [ZeHua Lu, arXiv:2611.30110v2](https://arxiv.org/abs/2611.30110v2) using the higher-moment convex-tangent framework introduced by Nakul Tiruviluamala (`Tir2026-4a-v2` on [Tao's Table 4a](https://github.com/teorth/optimizationproblems/blob/main/constants/4a.md)), extended here to moment order $K=9$ ($276$ verified positive anchors of $P_{8,60}$ on the denominator-$500$ grid), full $15$-step exact discount depth ($n_{\mathrm{cap}}=15$), packet width $W=207$, and histogram cutoff $1/(2\cdot 10^{12})$ ($222{,}533$ histograms). Application to the growth constant of caps in $\mathbb F_3^n$ requires Lu's construction and the validity of these parameter substitutions; this unrefereed study leaves that implication open to independent peer review. The asymptotic formula for progression-free subsets of integer intervals in [Erdős problem 142](https://www.erdosproblems.com/142) remains open.

## Reproduce the result

Verification package **2.0.0** includes the updated note (2.0), Lu's verbatim `tables.json`, the AST-zero-float Python verifiers, the complete Lean 4.36.0 project (13 declarations, 0 Mathlib dependencies), and the CI workflow. Earlier tags (`v1.0.0`, `v1.1.0`) are preserved for full reproducibility.

Use Python 3.12+ with its standard library, and Lean 4.36.0 through elan. Start in this directory.

~~~sh
python3 -I -B check_release.py
python3 -I -B verify_4a_record.py --full --controls
python3 -I -B check_lean.py
python3 -I -B check_inputs.py
~~~

The first command verifies all 20 listed file hashes and checks version agreement across `VERSION`, `CITATION.cff`, and `lean/lakefile.toml`. The second command verifies the `tables.json` digest, audits the verifier AST for zero floating-point literals/calls, enumerates all $222{,}533$ histograms at $K=9, n_{\mathrm{cap}}=15$, and runs five negative controls (including rejection at $z = 2.230432348$). Omitting `--full` substitutes the supplied lower bound $G_0$ and performs **zero** histogram evaluations. On systems with GNU coreutils, run `sha256sum --strict -c CHECKSUMS.sha256` on a clean checkout. Use `tectonic paper/Margins.tex` to re-typeset the note.

| Check | Expected observation | What would invalidate the check |
|---|---|---|
| Full packet computation | $222{,}533$ histograms (mass $> 0.9999999885$) and $G \ge 1684883248924785/10^{18}$ | A different count, invalid table digest, or smaller return |
| Rate calculation | $\lfloor 10^{18}L_{\rm calc}\rfloor = 28877351118834314899$, margin $\ge 8770981192/10^{18}$ | Nonpositive margin or disagreement with Lean inputs |
| Lean source replay | Thirteen named axiom reports in a fresh build (`12/13` zero-axiom) | Missing declarations, extra dependencies, warnings, or Lean error |
| [Comparison of inputs](check_inputs.py) | Ten definitional values match exact rational calculation | A discrepancy of even one unit on the integer grid |
| Controls | Next trial $2.230432348$, wrong exponent, wrong digest, invalid layout, and AST float check all behave as specified | Acceptance of any negative control or rejection for an unrelated reason |

## Scope of the mathematics

The [thirteen Lean declarations](lean/VerifyAxioms.lean) cover balanced layout validity, a universal algebraic hole-count identity, five fixed rational comparisons (including against `Tir2026-4a-v2` at `2.2304323250` and `v1.1.0` at `2.2304314751`), the scaled exponent and rate inequalities, the Markov tilt range, two division-free rational logarithm enclosures, and the exact values of both additive integer slacks (`187409090529506588` and `8770981192`). The universal hole-count identity uses only `propext` and `Quot.sound`; the other twelve declarations report **no axioms**.

The [clean replay](check_lean.py) compiles from source and audits all thirteen axiom reports plus six malformed-report controls. The [statement tests](lean/StatementChecks.lean) pin every named proof to its exact fixed-literal type alongside eight arbitrary-variable definitional checks, and reject both statement-weakening mutations (`True` replacement and weak upper bound). The [input comparison](check_inputs.py) independently re-evaluates the rational logarithm series and confirms exact agreement with `CapSet4aRecord.lean` plus rejection of a one-unit perturbation.

The [original table](tables.json) has SHA-256 `d16da24a2cca4162cc6371b3d47009007a584d21e3bf7f8b7e1f9d9999afee8f` (verbatim from ZeHua Lu). Its decomposition uses 187 stars, 400 edges, and 23 extra mixed pairs. The v2.0.0 trial uses packet width $W=207$, exact discount depth $n_{\mathrm{cap}}=15$, moment order $K=9$, dyadic quotient exponent $\gamma = 50178258279 / 2^{36}$, and Markov tilt $t = 26181/25000$. The convex-tangent polynomial $P_{8,60}(y) = \sum_{m=0}^{59} y^m/(m+8)$ is evaluated at $276$ verified positive anchors on the denominator-$500$ grid. No claim of global optimality is made.

## Interpreting the comparisons

| Reference value | Trial base ($2.230432347$) minus reference |
|---|---:|
| [Tir2026-4a-v2 (unrefereed candidate)](https://github.com/teorth/optimizationproblems/blob/main/constants/4a.md), `2.2304323250*` | `+0.0000000220` |
| [Don2026-4a v1.1.0 (this repo, tag v1.1.0)](https://github.com/0thernes/erdos142-capset-4a-lu-v2-record/releases/tag/v1.1.0), `2.2304314751*` | `+0.0000008719` |
| [d3lefts, proposal 1122](https://github.com/teorth/optimizationproblems/pull/1122), `2.23043147368*` | `+0.00000087332` |
| [ZeHua Lu arXiv:2611.30110v2](https://arxiv.org/abs/2611.30110v2), `2.230431461` | `+0.000000886` |
| Earlier merged `Tir2026-4a`, `2.2297163408*` | `+0.0007160062` |

These are exact rational comparisons against fixed reference numbers; starred entries (`*`) on Tao's table are unrefereed candidates, not peer-reviewed records. The rejection at `2.230432348` gives no upper bound for cap sets. Please cite [ZeHua Lu (arXiv:2611.30110v2)](https://arxiv.org/abs/2611.30110v2), Nakul Tiruviluamala's higher-moment refinement (`Tir2026-4a-v2`), and the exact commit/release of this verification package. Prepared with AI assistance under human direction; see [CITATION.cff](CITATION.cff).
