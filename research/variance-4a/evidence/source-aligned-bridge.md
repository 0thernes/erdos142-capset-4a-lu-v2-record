# 4a source-aligned conditional-transfer audit

Date 24 December 2026. This closes several mathematical proof obligations of the private quartic-variance trial 2.230432363468, not the entire cap-set construction. No change to the numerical endpoint or public repository. No claim of independent peer review, acceptance, or unconditional record.

## Pinned sources

ZeHua Lu, arXiv:2611.30110v2. Read-only local extracted packet under 01_Canonical_Repos/external-references/lu-2611.30110v2-src. Hashes of exact relevant sources and preceding quartic packet are in SOURCES.sha256. In particular:
- chain.tex, Table rows, equations (pi), (row-rate), and (L);
- quotient.tex, (score), Lemmas risk and ancestor, (tags), (map), (adjust), Proposition kernel and (inflated);
- assembly.tex, (D), (jensen), (moments), (gain), (ineq), Lemma bootstrap;
- flags.tex (projective), (base); joins.tex (strict); mixed.tex (fee), (mixed-rate); words.tex (B), (leaves-eq).
The preceding corrected baseline is GitHub 0thernes/erdos142-capset-4a-lu-v2-record at 4c586ce665cbcf25748f3a0f357658b69c2b8110. The stronger private quartic trial is ../Dot-4a-CubicJensen-2026-12-24/tower-refinement. Its exact verifier, tables and pair-count file were not modified. Full source expressions and all source-dependent assumptions are retained.

## Source-local rows, scalar substitutions, and tag classification

Independently regenerated Lu's 48 signed rows from the explicit masks, checking child compatibility by the number of marks per child rather than by Lu's bitwise expression. The compatible unordered triples are exactly 312 scalar-zero and 300 for each nonzero orientation. Five-leaf-compatible upstream triples induce 15 ordered input-state patterns. Risk score audit: 30 dangerous feasible cases in each orientation (BBE, both B's have R input and oriented scalar -1, total charge 18 needed); 1,024 other nonzero feasible ordered-state cases are safe after dropping all B charges. No negative feasible adjusted score in the local test.

For the ancestor step, restrict to designated B with unmarked continuation and partner continuation bits 0 and 1:
- partner marked count 1, scalar equality fails: 156;
- partner marked count 1, equality holds: 50;
- partner marked count 2, equality holds: 20.
For all 156 failures the upstream state pattern with designated H and exactly one other marked input is impossible. Replacing designated H by R supplies 156 feasible failure paths (negative control). Applying this twice verifies the local antecedent used for tag 2. This is an independent finite replay of the local row tests and their state transition logic, not a formal proof of the full geometric leaves or quotient.

Let j be the deepest active level. Tag1 at j means row RB and parent HBR; tag2 means row RB, parent RBR, grandparent HBR. Map (map) gives
u = sigma_(j-1)(s_p-a_(j-1) delta),
v = sigma_(j-2)(s_g-b_(j-2) delta),
c = -sigma_(j-2) a_(j-2).
Direct F3 substitutions checked 1,080 cases, and affine bijections verified for all nonzero delta, signs and scalar constants. The two exceptional columns v+c*r1, v+c*r2 are bijective in (v,c) when r1!=r2. Lean TagDependencies.lean formalizes these statements on ZMod 3 and proves exact tag dependency identities.

Coefficient a at level k can occur only as u at k+1 or c at k+2. The overlap at j and j+1 is exactly:

    tag(j+1)=2 iff tag(j)=1 and row(j)=RBR and row(j+1)=RB.

Proof: the former requires j-1 HBR, j RBR, j+1 RB, which is the latter; converse direct. Thus a tag2 u is always private. A tag1 u is private unless the next tag is 2. All b coefficients used as v are private. All c are classified shared, even if the corresponding preceding tag1 was not retained by the cap; this is conservative. All tag1 u classified shared by raw overlap are treated as shared even if the future tag2 falls beyond its retained cap. These conventions can discard legitimate extra gain but do not add one.

Actual D signs cannot enter a later tagged ancestor formula: tag1/2 parent must be HBR/RBR respectively, and tag2 grandparent HBR; D is not any B row. A D at its own level cannot be a tagged RB. Therefore a selected actual D sign appears only in its own packet's unadjusted score and adjusted discount weights, not in any other packet's adjustment predicate. The aggregate D/HB class has identical unordered score pair (-8,4), but HB signs may be reused and must not be treated as D-private.

These classifications were tested for all 14^4=38,416 abstract four-row histories, then for all 1,476 histories with true Lu input/output adjacency. There are exactly four valid overlap histories (including the free first row before HBR), and zero tag2-to-tag2 overlaps. No source dependence contradiction was found.

## Exact stationary history split and limiting distribution

The source fixes identical x_R,p choices separately within every R history subgroup (quotient.tex, (tags)). Define R1 = set of R inputs preceded by HBR; R2 = set of R inputs preceded by HBR then RBR; Rother = all remaining R inputs. With b_R=1-2x_R, b_H=1-2x_H and source pi, the exact stationary masses are R1=pi_H*b_H*(1-p), R2=R1*b_R*(1-p), Rother=pi_R-R1-R2. This is a five-state transition law over (Rother,R1,R2,H,M): HBR enters R1; RBR from R1 enters R2; all other R continuations enter Rother. At roots start R1=R2=0 and stationary pi on R,H,M; after two steps the history law is exactly stationary, agreeing with source warmup (first tagged level j>=4).

Conditional on RB at an interior level j, tag1=p1=R1/pi_R, tag2=p2=R2/pi_R. Among tag1 positions, the R1 group uses B fraction b_R and R continuation fraction 1-p, giving R2 positions at the next level. In the next R2 group the B fraction b_R is again imposed. Therefore the shared-tag1 fraction among all RB at j is (R1*b_R*(1-p)*b_R)/(pi_R*b_R)=p2. Free-tag1 is p1-p2. Thus joint types (shared tag1, free tag1, tag2, untagged) have exact probabilities (p2,p1-p2,p2,1-p1-p2), as used by the prior verifier. The rational parameter audit independently derives these masses using the exact optimized values, verifies all probabilities against the prior verifier, and proves them in TaggedMass.lean. The actual D fraction in D/HB is pi_M*d/(pi_M*d+pi_H*b_H)=d/(d+H0*b_H), also exactly the prior value.

For fixed h and fixed packet width w=207, all relevant type counts are rational multiples of N, once N clears their denominators and finite block divisibility. Uniform permutation sampling gives without-replacement ordered probabilities
prod_i (N a_i)_(k_i)/(N)_w.
They converge to prod_i a_i^k_i. In fact sampling w independent indices conditional on all being distinct is exactly the without-replacement sample, and probability of any repeat is <= w(w-1)/(2N). This coupling controls every bounded function of the finite packet types. Under limiting independent type law, conditioning on aggregate score classes leaves independent subtypes within each class (RB tag/share types; D/HB true D vs HB). Since W tilt only uses score classes and orientation signs, the conditional subtype law is unchanged. For fixed record and permutation W is positive and depends solely on independent sign sets in its own packet and level. All a,b coefficients remain uniform under that product tilt.

The exact joint profile used by the prior coefficient DP follows from reparameterization conditional on all nonselected signs. A shared tag1 has 3 shared u choices; its two replicas agree. A free tag1 has 3^2 private u choices across replicas. A tag2 has 3 common c choices and (3^2)^2 independent private u,v choices, total 243. Distinct positions and opposite directions use distinct coefficient indices. In one level and packet, shared u and shared c are from different indices, even though the same a may reappear elsewhere. Uniformity of the shared data within a single packet follows from the checked affine bijections; its joint law across packets need not factor. Discarding types outside total 12 or tag2 5 is conservative because each averaged variance term is nonnegative. For N<=12 there is no truncated-tag ambiguity at cap 15. For the baseline moments, raising Lu's cap from 14 to 15 is permitted: any subset of identified dispensable charges may be removed, and taking the minimum over readings remains safe. Both orientations retain their own first tagged conditions; their positions are disjoint. No adjustment is taken at levels 2,3.

**Boundary correction:** the shared-tag classification uses actual one-level lookahead. At the terminal level h there may be no j+1 to impose this split. Use the original non-private Jensen bound at the last level, or simply omit that level's gain in the final sum at bounded cost per chain, in addition to the first three levels. This loses O(1/h) after normalization. The interior margin and asymptotic G are unchanged. No finite-h claim that all levels have identical new gain is made.

## Finite conditional-expectation bridge

Write nu=(j,P), W_nu=A_nu^(-g) before adjustments, Z_nu=E W_nu; A'_nu=A_nu(1-D_nu). For each fixed record and permutation, W factors over independently sampled packet signs. Normalization gives exactly

    E product(A'_nu^(-g)) = product Z_nu * E_* product((1-D_nu)^(-g)).

Here E_* includes the independent uniform a,b. The remaining function of all signs and coefficients can be arbitrary; normalization does not require the D's independent. Lean ConditionalTilt.normalized_product and tilt_identity check the product law and arbitrary coupled integrand identity.

After fixing all shared data Y (including non-selected signs, shared coefficients, record/permutation/type classifications), remaining private coefficients and selected actual D signs occupy disjoint groups. Their conditional measure factors across nu: under W tilt the sign group within a packet can be nonuniform and internally correlated, but its weight depends only on that packet; conditional on other signs these group measures are independent across packets. Coefficients remain uniform. The dedicated private group factor only affects its own D_nu by the overlap classification above. Thus conditional expectation factorizes:

    E_*[product (1-D_nu)^(-g) | Y]
      = product nu E_*[(1-D_nu)^(-g) | Y].

Lean ConditionalTilt.conditional_factorization checks finite product integration. Apply log/exp Jensen across Y to obtain

    log E_* product((1-D_nu)^(-g))
      >= sum_nu E_Y log E_*[(1-D_nu)^(-g) | Y],

checked as shared_jensen. The previous quartic local inequality therefore applies to actual finite private conditional distributions, rather than incorrectly assuming all original adjusted factors independent. FiniteProjection.normalized_KL_gap verifies exactly the normalization a=(E[x^(-g)])^(-1/g), a in (0,1] for x=1-D in (0,1], and that the averaged KL expression is log E[x^(-g)]+g E log x. This binds the preceding moment theorem's normalization, which had previously only been justified in prose.

For the ordinary, cubic and quartic private coefficient channels, conditional on the signs and shared coefficients D=U+V with independent direction variables U,V. FiniteProjection.anova_identity checks exact orthogonal projection:
Var(Z)=Var(E[Z|U])+Var(E[Z|V])+E[residual^2] for arbitrary Z(U,V). Therefore the lower bound in either direction is valid simultaneously, not an incorrect sum of conditional variances (which can overcount interaction). Pairwise variance identity also checked. Prior tower's monotone shifted increments give the exact cubic lower pair channel and quartic pair channel in verifier. Degree weights W u^2, W u^3, W u^4 are nonnegative; omitted terms decrease bound.

For the actual D sign gain, condition on subtype count and select k actual D signs by deterministic ordering, independent of signs. For d D/HB positions, true D count is binomial in limit, partitioned into [k,k+7] disjoint groups, last group gathers the tail. Within each group integrate k actual D signs; other signs fixed. Law of total variance (checked) ensures coefficient gain survives plus the variance of conditional mean over selected signs. Before taking this last variance, averaging over shared coefficients can only lower it (variance_mixture_le checked using ANOVA and total variance). The resulting conditional mean is u_+ d_j + u_- d_(b-j), because private and shared coefficient affine laws become full uniform marginals and are independent of selected D signs. Thus the prior orientation covariance formula is justified. The signs are weighted by W, not assumed fair after tilting. At fixed total score S_++S_-, u_+ increases and u_- decreases, so their covariance is nonpositive (checked opposite_score_weights, covariance_pairwise, covariance_nonpositive). Ordinary variance uses the diagonal lower and cross lower; if cross negative, multiply it by upper mean product. Averaging the variance over disjoint subtype events and dropping tiny events is conservative.

## Numerical bound directions and bootstrap

Prior exact numerical bounds reviewed: score W in (0,3), reciprocal brackets from floor t^S; outward dyadic powers. Degree-1 W u brackets use prior <=4 U-unit upper lift; degree 2/3/4 lower arrays nonnegative. Conditional covariance C-A^2/Z uses lower C, upper A, lower Z, then clamps to zero; cross F-AB/Z uses lower F, upper A,B, lower Z and clamps at -Z_hi. Exact cross covariance in [-Z,0] because u in [0,1] and opposite ordering proven. The first moment table floor error <=j+3 U units from U2=2^96 discount floor, U=2^64 moment floor, subsequent one-floor binomial steps. Thus existing upper mean product and lower diagonal directions are conservative. Low-probability histograms not included use baseline lower loss -16*w*log t before per-chain normalization (A<=t^(16w), g<=1), and omit nonnegative gains. Added packet contribution accounting already independently verified in preceding quartic packet.

Source mixed.tex's hole placement count applies to every positive balanced length list with one hole-free block and all others containing one hole. The exact sum product over other blocks replaces Lu's coarser common bound, independent of lambda. The 8 optimized (j,B) lists all satisfy m_i>0, m_i<=j, sum m_i=j(B-1), with exact placement count identity verified. Previous verifier's 23 disjoint joined star pairs allow interpreting b_sum as nonnegative sum of unpaired star terms and joined terms (not arbitrary subtraction).

The original bootstrap loss <=14 is preserved for actual changed parameters. T_r loss at most one from source monotonicity/homogeneity; star rates loss <=1, eta0 <=2, joined pair loss <=1+1/j <=2, eta<=3, xi_j<=3+4/(B-1)<4. For each mix, loss <=(1-1/j)loss(a)+(loss(b)+loss(xi))/j. Exact bootstrap_loss.py checks existing lengths, symbolic loss exponents, all layout counts, and direct total leaf/row loss <0.163952 using source formulas (still conservative). We retain source coarse 14, so 21 log(Lambda/z)>0 contradiction goes through on its original hypotheses and the improved positive endpoint margin. This does not create a new numerical endpoint or remove proof dependencies elsewhere. TaggedMass.bootstrap_contradiction checks just this final log algebra, not the limiting cap theorem.

**Result:** no change needed to the existing conditional endpoint 2.230432363468 or numerical G. Source-aligned classification, local checks, finite projection, conditional product factorization and normalization are substantially strengthened. The full source construction is still external: physical alphabet geometry and recovery beyond audited row predicates; star-window, projective label and mixed word construction; retention existence and kernel/cap-product proof; exact conversion of all numerical moment arrays and two-limit asymptotic construction into one compiled Lean theorem. No claim of independently accepted bound or unconditional improvement. Next work should formalize the actual coefficient allocation of a whole finite layout and connect the exact histogram moment table to local Lean statements, then formalize source combinatorial construction and asymptotic rate.

## Final proof receipts and reproduction

Lean 4.35.0 with pinned Mathlib checkout used by row-memory project. Every final check completed with exit 0 and warningAsError. New named reports, all restricted to the three standard axioms (some use fewer):
- TagDependencies.lean: 11 (tags_final.log).
- TaggedMass.lean: 7 (mass_attempt1.log, successful first attempt).
- ConditionalTilt.lean: 4 (tilt_final.log).
- FiniteProjection.lean: 11 (projection_final2.log and freshly emitted olean, projection_olean.log).
- LocalMomentClosure.lean: 1 (local_moment_final2.log). Imports both the newly checked finite KL normalization and the exact earlier N=2 variance tower to prove the actual finite expectation inequality on normalized p, x in (0,1], g in (0,1], with the true log expectation on the conclusion. No premise claiming the Jensen gap as an input.
Total **34 new named passing mathematical statements**; the 13 copied MomentTower.lean reports (moment_tower_import.log) are previous work, not counted again. Earlier failed logs are explicitly not proof evidence. No fresh independent leanchecker --fresh of Mathlib closure.

Independently run python -B source_audit.py and python -B bootstrap_loss.py in this audit directory. Final logs source_audit_final.log and bootstrap_loss.log. Reuse the pinned previous source as referenced by each script; SOURCES.sha256 records its bytes. From the pinned row-memory project lean directory use lake env lean <absolute audit dir>/<file>.lean on TagDependencies, TaggedMass, ConditionalTilt, FiniteProjection, MomentTower. For the last local inference, build FiniteProjection.olean and MomentTower.olean with lake env lean --root=<audit dir> -o <audit dir>/<name>.olean <audit dir>/<name>.lean; extend LEAN_PATH by audit dir and run lake env lean --root=<audit dir> <audit dir>/LocalMomentClosure.lean.

No digit tuning in this pass. The previously replayed full 222,533-histogram numerical result remains precisely as before. Its independent source/probability replay here is not a new full histogram replay.
