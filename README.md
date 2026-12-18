# Ternary Cap Set Growth Constant: Certified Lower Bound `C_4a > 2.2304314751*`

**Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, WA, USA)
**Upstream Mathematical Foundation:** ZeHua Lu, *A Constructive Lower Bound for the Growth Constant of Ternary Cap Sets: Two-Color Recursion and Closed-Walk Synchronization*, [arXiv:2611.30110v2](https://arxiv.org/abs/2611.30110) (Theorem 1.1).

## Result Summary

Within ZeHua Lu's exact two-color recursion and closed-walk synchronization framework (`arXiv:2611.30110v2`, preserving the verbatim `tables.json` SHA-256 `d16da24a2cca4162cc6371b3d47009007a584d21e3bf7f8b7e1f9d9999afee8f`, stationary law `(a, b, p, u, v, r)`, packet width `W = 205`, `187` stars / `400` edges / `23` extra mixed pairs, and all `1,108,665` packet histograms), four assumption-preserving exact refinements sharpen the certified lower bound on the ternary cap-set constant `C_4a`:

| Bound | Source | Value | Gain vs. Prior |
|---|---|---:|---:|
| Merged `teorth/optimizationproblems` `[Tir2026-4a]` | N. Tiruviluamala (Dec 16, 2026) | `> 2.2297163408*` | baseline |
| Published preprint `[L2026]` (`arXiv:2611.30110v2`) | ZeHua Lu (2026) | `> 2.230431461` | `+7.15e-4` |
| Open `teorth/optimizationproblems` PR `#1122` | `@d3lefts` (Dec 17, 2026) | `> 2.23043147368*` | `+1.27e-8` |
| **This repository (exact zero-float + Lean 4.36.0 core)** | **A. S. Donahue (`0thernes`, Dec 18, 2026)** | **`> 2.2304314751*`** | **`+1.42e-9`** |

*(Asterisk `*` follows the `teorth/optimizationproblems` convention for unrefereed / computer-verified refinements subject to independent review.)*

## Four Assumption-Preserving Refinements

1. **Tighter quotient exponent $\gamma < \log_3 z$:** `quotient.tex` in `arXiv:2611.30110v2` requires only $\gamma < \log_3 z$. Lu used $\gamma = 200710806717 / 2^{38}$; raising this to the odd-numerator dyadic rational $\gamma = 200712935147 / 2^{38}$ strictly satisfies $\gamma < \log_3(2.2304314751)$ and increases the exact packet return `G` by `+2.1e-8`.
2. **Sharper Markov tilt `t` at `W = 205`:** Updating `t = 1047/1000` to `t = 10471/10000` (consistently in `discounts()`, `exponent()`, and the exact tail penalty `16 * W * exactlog(10000, 10471)`).
3. **Degree-80 convex tangent family:** Replacing the 12-point degree-40 tangent table in `compression.py` with the degree-80 convex Taylor polynomial $P_{80}(y) = \sum_{j=0}^{79} y^j/(j+1)$ evaluated across the denominator-1000 grid $y \in [0, 715/1000]$ (every anchor verified $h - yg > 0$, $g \ge 0$). Recomputing all `1,108,665` packet histograms in exact integer arithmetic yields:
   - **`G_exact = 0.001691898533916425`** (vs. `d3lefts #1122` `0.001691875711468436` and Lu v2 `0.00169184863569279`).
4. **Exact balanced-hole layouts & optimal extra mix widths:** Using the exact balanced hole-count ratio $W(j, B) / j^{B-1}$ on the 8 mix lengths `(57, 2319), (85, 2313), (107, 2310), (141, 2307), (182, 2305), (250, 2303), (639, 2301), (4528, 2300)` (also used in `d3lefts #1122`) together with individually optimized positive mix widths `j` on the 23 `extra` mixed pairs (all satisfying `assembly.tex` loss $\le 2$ for every $j \ge 1$).

Exact verified margin at `z = 2.2304314751`:
- `L_val  = 28.877330022092721151`
- `G_val  = 0.001691898533916425`
- `margin = L_val + G_val + 36 * log(1 / z) = +1.044280281301e-10 > 0`
- Negative control `z = 2.2304314752` yields negative margin and is rejected.

## Honest Verification Boundaries

- **Zero-Mathlib Lean 4.36.0 (`lean/CapSet4aRecord.lean`, `lean/VerifyAxioms.lean`):** Machine-checks (zero `sorry`, zero `native_decide`, standard kernel axioms only) the general balanced-layout hole-count identity, validity of all 8 `(j, B)` layouts, strict rational dominance over prior records, strict quotient-exponent admissibility $\gamma < \log_3 z$, and positivity of the final $10^{18}$-scaled rational rate margin `L_lo + G_cert > 36 * ln_hi(z)`.
- **Pure-Python zero-float exact verifier (`verify_4a_record.py`):** Verifies the SHA-256 of verbatim `tables.json`, all Lu v2 layer/cycle/shape/R-meets/L-overlap combinatorial invariants, exact rational rate bounds, 4 adversarial negative controls (`--controls`), and full 1,108,665-histogram exact integer recomputation of `G` (`--full`, ~48s).
- **Modular dependence:** The analytic reduction from `(L, G, \gamma)` to `C_4a > z` is Theorem 1.1 of ZeHua Lu (`arXiv:2611.30110v2`), which is not re-proved from first principles in Lean here.

## Reproduction

```bash
# 1. Fast exact verification + 4 adversarial negative controls (~1s)
python3 verify_4a_record.py --controls

# 2. Full exact 1,108,665-histogram recomputation + negative controls (~48s)
python3 verify_4a_record.py --full --controls

# 3. Zero-Mathlib Lean 4.36.0 kernel verification (~3s)
cd lean && lake build && lake env lean VerifyAxioms.lean
```

## AI-Assistance Disclosure

Prepared with AI assistance (Antigravity / Gemini) under human direction, mathematical auditing, and live exact local and CI verification by Alexander Stephen Donahue.
