# Correction of the v2.0.0 packet verification

The prior v2.0.0 numerical trial at 2.230432347 should not be cited as
a valid finite certificate. This is a self-correction; the original
source and tags remain available for historical reproducibility.

## Bug

Lu's [arXiv:2611.30110v2](https://arxiv.org/abs/2611.30110v2),
quotient.tex (the adjusted score) and assembly.tex (the nine
readings), define m as the global minimum of the nine failure counts.

A sorted row (a,b,c) is encoded as a+32b+1024c. Numeric sorting
prioritizes c and then b, not a. Consequently the former
`bins[key & 31] += cnt` could mistake a larger row minimum for the
global minimum. The new update extracts all three low entries and takes
their minimum. In particular, the physical four-tag conditions
(u,v,c)=(1,0,0),(1,0,1),(2,0,0),(2,0,1) with predicate
r=u or h=v+cr over F3 yield sorted rows (0,4,4), (1,1,2), (1,1,2).
The obsolete extraction returns 1 and the correct minimum is 0.

The defect is reachable (not an arbitrary corrupt input). Because
(1-t^(-9m))^k is increasing in m for t>1, the erroneous calculation
can overstate moments. The independent regression enumerates raw
physical readings for 1–4 tag-2 conditions and compares the mixed-tag
tuple and packed dynamic programs through depth 8. Lean provides a
generic low-entry extraction lemma and a reachable counterexample.

## Exact corrected numbers

At the old exponent, the corrected nine-moment full packet gives
G floor 1680486399035998/10^18 and a negative lower margin
-4388078907564/10^18 at the old claimed base. With corrected minimum,
a new dyadic exponent, and a full replay, the replacement trial is
2.230432074522, with packet floor 1680486090123582/10^18,
rate floor 28877351109329704298/10^18 and outward rate slack
3166808/10^18. The new trial is a **conditional finite rate test**.

The same old extraction occurs in Nakul Tiruviluamala's
[pinned verifier](https://github.com/theslyprofessor/opt-certs-2026-12/blob/059163751e408b5b9ebebb0ce750ddda023480d0/C_4a_v3/verify_c4a_v3.py)
(SHA-256 5506803412ff028a5f051b6bcc1dd53e17a0017e329ea37233ba261b2bdc9e26).
An audit changing only that extraction produced 155,346 histograms,
G floor 1680177945945988/10^18 and lower margin
-4342271724252/10^18 at 2.2304323250. This is not a disproof of
the proposed asymptotic inequality or a judgment on its author.
No third-party code is redistributed here. Lu's original
anc/compression.py and the earlier Donahue revision
[a20b61c](https://github.com/0thernes/erdos142-capset-4a-lu-v2-record/tree/a20b61c283e2d6ea4ece61b7f72f9f00ebe46764)
use lexicographic tuples and do not exhibit this particular error.

The exact integer arithmetic in the earlier Lean module did not test
that the supplied G was a valid packet lower estimate. This is why
the new release adds the concrete and universal packing proofs,
independent regression, and full replay gate rather than relying on
unchanged axiom reports. The outer cap-set proof and altered
parameter transfer still require independent review. All credit for
the cap construction and higher-moment framework remains with Lu
and Tiruviluamala.
