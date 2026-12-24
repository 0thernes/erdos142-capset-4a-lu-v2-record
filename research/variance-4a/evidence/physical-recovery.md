# Third-pass 4a physical geometry, discrete recovery and finite row-layout reduction

**Private audit, 24 December 2026.** Pinned Lu arXiv:2611.30110v2 local source tree and private corrected quartic trial verifier. Nothing in the public research repos or older packets changed. No new value, priority, peer review, certified Lean status or 4a unconditional claim. The current target remains conditional >2.230432363468.

## 1. Actual finite alphabet geometry and support replay

replay_physical.py reconstructs the entire F3^7 universe as coordinate tuples and recomputes zero-sum third vectors through tuple arithmetic, independently of the source integer digit routine. It only reads literals from the pinned source geometry.py via AST and never executes that verifier. All substantive checks use explicit failure guards, not Python assertions.

The exact source geometry passes:

- 160 seed points, 200 ordinary O, 183 marked M, 74 special T, with 22 members of T outside M. U=229, V=88, old special T=56. O/M/T have respectively 80/427/126 proper unordered lines. All specified individual colourings and isolated/fibre/star sizes match.
- All 52,441 ordered U-pairs (including repetitions) exclude an ordinary third point. All 40,000 ordered O-pairs are checked; the 2,112 pairs with third point in T have opposite signs f. Any proper O-line is monochromatic for f. Two source-aligned mutations (marking an ordinary point; flipping one sign on an ordinary line) are detected.
- Four 29-point star subclasses each have six isolated points, 11 disjoint endpoint pairs and a single common centre. Special 28/18/28 fibre line counts, centre/endpoints and bipartiteness pass. Distinct bipartite component orientations can change reported part sizes, but the rate formula uses their sum, not balanced sizes.
- Independently enumerate every nonconstant unordered triple with repetitions of the 27 and 432 support masks: 3,627 + 13,529,952 triples, respectively. All have an exactly-two-ones witness. All three source transfer polynomial matrices match. The zero-insertion mutation has a two-copy witness failure.
- Enumerate all eight ordinary alternation state triples, with 31 allowed directed edges and 21 nonconstant labelled transitions. Track disagreement from common start 000: the only reachable flagged states have one 1, with no return to 000. This validates the finite automaton independently. LuAlternationDraft.lean is a small candidate kernel formalization of the same finite transition laws and arbitrary path recovery; it was not compiled because the parent is running Lean sequentially on MSI. No axiom report is claimed.

The source's own verifier checks this geometry; the novelty of this increment is an independently written replay and the source-specific boundary below, not novelty of the mathematics.

## 2. Explicit discrete recovery reduction

Let a full layout of signed rows for N parallel height-h chains satisfy the ordinary alternation and marked auxiliary-label synchronizations, with leaf filling sets that are actual caps on the respective grouped O/M/T positions. Fix common root states, terminal vectors and all previous-history conventions. We do not assume that a cap of the claimed rate exists; that is a later separate obligation.

**Bottom-to-top exclusion.** Consider a zero-sum triple of retained records, repetitions allowed. At each terminal/leaf position two marked and one ordinary are impossible, because both possible marked alphabets M,T lie in U and the independently checked condition is 0 not in U+U+O. At a deepest link, therefore every six-child mask position avoids exactly two marks. The 312 compatible scalar-zero signed-row triples (row_layout.py checks these from the literal 48-row table) also avoid exactly two marked inputs. The input is the continuation mark of its parent. Induct on depth to establish compatibility at every link. This uses no rate or statistical approximation.

**Top-to-bottom recovery.** At a level where earlier signed rows agree, the input/history groups agree. In an ordinary group the local row classification permits only constant or ABC/ACC/BCC type triples. The automaton starts and ends in 0 for every path; with no prior disagreement, all three states agree, and the first nonconstant triple must be BCC from common state 111. It leaves exactly one state at 1. From there every compatible move preserves one state at 1, so the common terminal 000 is impossible. Thus types agree at all positions; the finite scalar-zero test also forces equality of the signed rows if the types all agree.

At the marked group, compatible scalar-zero rows are constant, DDZ, or EEZ, with equal non-Z masks in the latter two. The auxiliary label sums are zero: D signs opposite for DDZ, E labels +/- f opposite for EEZ because the selected child from the two E masks is ordinary and that of the Z mask is T; for three identical E rows, its selected ordinary child is a zero-sum triple in O on which f is constant (also true for all-equal points). Constant D and Z rows trivially have zero-sum equal labels. The already imposed ternary cap on auxiliary labels forces all strings equal. DDZ/EEZ would have two nonzero opposite labels and one zero, so are excluded. Signed rows agree. Repeat to the terminal height. Then the common layout gives the same O/M/T coordinate classes for the three records, and the three actual filling caps enforce equality of their fillings. This proves zero-sum record equality and record injectivity (if two records map to the same vector, use two copies of one).

**Boundary:** This is a direct source-aligned proof of Proposition recover, given the actual synchronized codes and filling caps, not proof of their retained sizes. The independent replay supplies the finite geometry hypotheses. The quotient's nonzero-message deepest-level score exclusion, and the actual retention/moment binding, remain distinct obligations.

## 3. Exact symbolic row-layout existence at changed parameters

row_layout.py parses only rational literal assignments from the pinned private quartic verifier, matching x_R=.05226272, x_H=.04970677, p=.51047286, u=.16779382, v=.33515325, r=1.16058277, J=3327, packet width w=207, balanced hole layout B=2300. It computes actual stationary masses and three regimes: root, first transition warmup, then stationary from the second transition. Each regime sums to one; aggregate R/H/M proportions are fixed; R has exactly the three history groups required by the actual code.

A single explicit admissible scale for every height is

    N0 = 68469203024803137842623676611630040409564971923828125000000000000000000000000000

(266 bits, 80 digits). Every N=k*N0 with positive integral k clears the root/warmup/stationary group sizes and all destination counts, w=207 divides N, and marked positions split exactly into blocks of J(B-1) with B-1 holes in each. The balanced block lengths are 1,027 copies of 3,325 and 1,273 copies of 3,326. All exact quotas for all three regimes are in layout-results.json, including tagged lookahead proportions and the unchanged leaf counts. This is a symbolic existence certificate; no array of size N0 was materialized.

**Constructive layout step.** Given the actual ordered chains in one R-history or H subgroup of length g, choose 2A ordered non-B positions where A=C=g*x; put A,C alternately. Choose signs for C. Split the remaining B positions into their exact destination counts; each destination has 10 signed B choices. The next state's history subgroup identity is determined by the row chosen, and the exact mass transition proves conservation. For marked positions, use the fixed consecutive mixed blocks, choose one hole-free subblock and one hole in every other subblock. On non-hole positions choose D/E in exact quotas and then their destinations; on holes choose Z destinations. The signed multiplicities are D_H=2,D_M=10,E_R=E_M=5,Z_H=1,Z_M=2. The finite local test confirms every required category exists. This is executable as a conceptual finite construction for any N=kN0 and h, irrespective of the astronomical scale. Positivity of every structural factor follows without asymptotic assumptions.

## 4. Uniform finite row-count loss without Stirling

For an ordinary subgroup let A=C=a, B_R=b_R, B_M=b_M, g=2a+b_R+b_M. The exact number of unretained row assignments is

    binom(g,2a) * 2^a * binom(b_R+b_M,b_M) * 10^(b_R+b_M).

For the marked group let D=d_H+d_M, E=e_R+e_M, Z=z_H+z_M. Let P=sum_i product_(j != i) m_j be the positive exact mixed-hole placement count for one group of B balanced lengths. The marked group has size J Z and Z divisible by B-1. The exact number of unretained row assignments is

    P^(Z/(B-1)) * binom(D+E,D)
      * binom(D,d_H) * 2^d_H * 10^d_M
      * binom(E,e_R) * 5^E
      * binom(Z,z_H) * 2^z_M.

Source rate K_M replaces the structural hole factor by the *retained* pointwise factor involving J*eta_prime; that random retention input remains a separate premise. We do not count unretained assignments as cap size.

For every 0<=k<=n, including endpoints with 0log0=0,

    binom(n,k) >= exp(n H(k/n))/(n+1).

Proof: set p=k/n when 0<k<n. At j=k, the Bin(n,p) probability is a mode, since adjacent ratio ((n-j)/(j+1))*p/(1-p) is decreasing, above one at j=k-1 and below one at j=k. The maximum of n+1 probabilities summing to one is at least 1/(n+1). Rearrange; n=0,k=0 and p=0,1 are trivial. The script exercises all 665 exact small cases n<=35 with integer arithmetic.

There are at most four ordinary groups each with two binomial factors and four marked binomial factors, at most 12 per level. Each contributes at worst log(N+1). Therefore the finite structural log-count is bounded below by its exact entropy expression minus at most **12 h log(N+1)**, with all quota-dependent multiplicities exact. This is o(N) at fixed h, so for every positive epsilon choose integral k large enough that 12 h log(kN0+1)/(kN0)<epsilon. The construction accepts all depths and all such multiple scales. This explicitly discharges the row-layout integrality and ordinary row entropy limiting piece of the source proof; it does not discharge the retained-word/leaf rate contribution or the final finite-cap existence premise.

## 5. Finite retention selection helper

Lu's active-position lemma may take a simple uniform constant 1/2: for a random linear map restricted to an a-coordinate subspace, the full rank probability is the exact product over j=1..a of (1-3^(-j)). It is at least 1-sum_(j<=a)3^-j = (1+3^-a)/2 by induction on factors in [0,1]. This bound holds for every a including zero. A uniform guessed active count succeeds with probability 1/(s+1), and for any fixed image y a random translated cap C in F3^a contains y with probability |C|/3^a, since there are exactly |C| translations satisfying containment. These independent selections give the explicit finite pointwise bound |C|/[2*(s+1)*3^a]. Given actual |C| >= c_lambda lambda^a, this is >= c_lambda beta^a/[2(s+1)] with beta=lambda/3. The synchronization argument is exact: all three images coincide; all coordinate differences are supported on the active coordinates of the first record (hypothesis), where the map is injective. A weighted sum over fixed words/records and a finite average then select a common set of random choices with at least its expected weighted total. No independence of survival events across records is required.

This removes an unspecified constant from one local rate input. The exact active-count fixtures for depths 1..99 pass. It is not a proof of the difficult one-hole or mixed-block rate eta/eta_prime, which uses other random column, pivot and projective code lemmas.

## 6. Scope and next Lean tasks

The earlier v8 finite assembly interface still requires actual synchronized word/leaf codes of the specified rates, quotient and selected-coset/cap-product assembly, source literal binding of moment arrays, and proof of the corresponding numeric L/G lower floors. This packet makes the physical, discrete, integer-quota and structural-count parts checkable separately. It does not provide the actual cap witnesses or prove the full 4a target. The direct row count and fixed-height error are suitable next formalization after the small automaton: a general binomial mode bound, exact integer quotient/partition lemma and a per-level entropy telescoping lemma. No heavy Lean process was started.

## Reproduction and receipts

The two Python 3.12 scripts read pinned source paths relative to this audit directory. Run:

    py -3.12 -B replay_physical.py
    py -3.12 -B row_layout.py

Both pass. Exact output JSON is source-bound in SHA256SUMS. The separately retained source-hash map in results.json and source_verifier_sha256 of layout-results.json identify actual inputs. Uncompiled LuAlternationDraft.lean is candidate-only; if built later, retain process exit, exact axioms and source hashes.
