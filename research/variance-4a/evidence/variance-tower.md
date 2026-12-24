# Two-step discount variance tower (cubic and quartic)

Private conditional candidate, 24 December 2026. This supplements the checked cubic packet ../REVIEW.md. Scope, Lu's source attribution, stationary tag-sharing hypotheses, and missing cap-construction assembly remain unchanged. The analytic theorem is not a proof of the actual cap-set bound without those hypotheses.

The N=2 case of the variance tower is now checked in Mathlib:

    H >= g^2 [(D-D0)^2/2 + (D^(3/2)-D0^(3/2))^2/3 + (D^2-D0^2)^2/4].

The exact derivative argument from the prior REVIEW specializes to the polynomial
P(u,v)=(v-u)^2/2+(v^3-3vu^2+2u^3)/3+(v^4-4vu^3+3u^4)/4.
Here u=min(D,D0),v=max(D,D0). The cubic surplus is u^(3/2)(sqrt(v)-sqrt(u))^2(2sqrt(v)+sqrt(u))/3 and the quartic surplus is u^2(v-u)^2/2; both nonnegative. Lean checks P_squares, the derivatives H_deriv_lower2 and H_deriv_upper2, tower_bound (integrated via monotonicity) and discount_tower_2 (verbatim KL form). The ordinary variance coefficient remains g^2/2, the cubic coefficient becomes g^2/3, and the quartic coefficient becomes g^2/4.

The finite centering argument and conditional ANOVA from the preceding packet apply also to polynomial F(D)=D^2. For two independent directional coefficients U,V, conditional means of (U+V)^2 are orthogonal after centering; the shifted increase is at least the direct increase u^2-v^2, since ((u+t)^2-(v+t)^2)-(u^2-v^2)=2t(u-v)>=0. The square-difference term is exactly u_+^4(d-d')^2(d+d')^2 (where u_+ is the positive orientation weight). The new channel is E[(d-d')^2(d+d')^2]/2. The new cubic weight in the numerical replay is (2/3)g^2 times the single-direction cubic channel; quartic weight is (1/2)g^2 times the corresponding degree-4 channel. Ordinary and orientation contributions remain separate.

Prior first full run completed at 2.230432363468, but its quartet diagnostic accumulator omitted histogram weight. The actual packet gain uses the weighted contribution correctly. Its raw log is retained as tower_salvage.log. The audit attempt deliberately asserts the gain partition and detects the missing diagnostic weight. The final corrected accounting must satisfy exact identity earn = jensen + ordinary + cubic + quartic + orientation before the result is accepted.

Source: inherited exact 371 conditional minimum-pair profiles (unchanged SHA 813d953b0ef23ac30e111aca08d02f0f939a6738c8e70040587f5c67aba5191e) and Lu tables (SHA d16da24a2cca4162cc6371b3d47009007a584d21e3bf7f8b7e1f9d9999afee8f); verifier AST zero-float; 222533 histograms. No repository mutation or claim of independent peer review. No public submission.

## Final accounting-asserted result

The corrected full replay completed in 109.140 s. Accounting assertion passed; the omitted-weight diagnostic mutation was rejected on the earlier full run (tower_salvage_audit.log). The arithmetic value in the original and final runs agrees exactly. Parameters g=50178258363/68719476736, 222,533 histograms, covered mass floor 999999988521751086/10^18.

| component | floor times 10^18 |
|---|---:|
| base | 1392831400335472 |
| ordinary Jensen increment | 287659809258177 |
| ordinary private coefficient variance | 2762640216547 |
| cubic private coefficient variance | 591258567201 |
| quartic private coefficient variance | 202741791482 |
| orientation variance | 1091862332385 |
| total packet G | 1685139712501266 |

**Conditional trial 2.230432363468**, improved by 0.000000016669 over the already improved cubic trial, by 0.000000038468 over the nominal starred Tiruviluamala value 2.230432325000, and by 0.000000016468 over our invalid prior trial 2.230432347000 (prior certificate is not rehabilitated). L floor 28877351119408753638/10^18, margin floor +9408928/10^18, exact rate slack +9408912, gamma slack +415281992665870692460. The adjacent 2.230432363469 fails at margin floor -6696558/10^18. This is a lower-bound trial under the explicit structural transfer assumptions, not an unconditional theorem or accepted rank.

TowerVariance.lean final elaboration (tower_final_lean2.log) has 13 named standard-axiom reports, six inherited from the cubic proof, seven added, including square_shift_increment and av_tower_gap. WarningAsError is enabled and final output contains no errors or warnings. No fresh independent kernel replay. TowerEndpoint.lean has eight axiom-free checks: log brackets, integer outward slack, gamma slack, strict improvement, strict above old invalid trial, and negative weakened G. Its log is tower_endpoint.log. Controls include the adjacent-decimal rejection, removed-cubic and removed-quartic rejections, 441 exact transformed-distance checks, and all 371 moment profile dominance/conservation checks with unchanged count file SHA. Failed intermediate Lean logs are preserved and not proof evidence. The complete arbitrary-N variance tower remains a separately justified prose theorem.

Reproduce from this directory: python -B cubic_salvage.py (redirect stdout/stderr to tower_salvage_final.log), python -B controls.py, lean TowerEndpoint.lean. In the pinned row-memory Lean 4.35.0 project, lake env lean <absolute path>/TowerVariance.lean. Source code used Python 3.9.13, only stdlib; the result depends on the same source-faithful Lu tag classification and external construction/assembly as ../REVIEW.md. No public write.
