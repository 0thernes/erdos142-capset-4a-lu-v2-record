# Variance-enhanced 4a computational candidate (review supplement)

**Candidate, not a release replacing v3.0.0:** strict lower trial 2.230432363468, with Lu v2 source construction as the cited mathematical dependency. The existing erratum and original corrected finite test remain unchanged. The candidate carries an asterisk in any proposed catalogue submission; no independently verified, end-to-end Lean or merged world-record claim.

Start with 4a-review.pdf, the detailed SOURCE_ASSEMBLY.md and NUMERICAL_BINDING.md, and the earlier proof notes in evidence/. The retained-record argument uses the sparse-word/leaf constructions in Lu arXiv:2611.30110v2 and proves the parameterized layout and common quotient assembly using those lemmas. Its enhanced conditional packet moments use the locally checked variance and shared/private dependency interfaces. A separate author review is required for any submission to the catalogue.

## Replay

Run from the repository root with Python 3.12 and g++:
    python3 -B research/variance-4a/replay.py --full

The wrapper stages a temporary directory, uses existing root tables.json after checking its pinned digest, independently regenerates all moment profiles and checks every cell, replays exact full packet computation and the raw discount census, checks physical binary flags and local dependency controls, and asserts the complete numerical endpoint JSON. No changes to tracked files. --quick omits the expensive endpoint/histogram checks and is not a full replay.

Full expected candidate: 222,533 histograms, G floor 1685139712501266/10^18, L floor 28877351119408753638/10^18, strict real-log grid slack 9408912/10^18. Neighbor 2.230432363469 fails the lower-margin test. Binary geometry fixtures and two-replica calculations do not by themselves imply an asymptotic cap theorem.

The Lean source files were checked locally in Lean 4.35.0 (Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679 for Mathlib-backed modules; finite pivot tables used 4.35.0-rc2). In a pinned Mathlib checkout run lake env lean on the files in lean/ and BinaryFlags.lean; compile CapacityGrowth, OuterAssembly, FiniteProjection, MomentTower to olean files before PinnedCapTransfer and LocalMomentClosure and place that directory in LEAN_PATH. These are local gates, not a full formal proof of the asymptotic result. The older repo CI remains on its original zero-Mathlib baseline.

AI assistance: Multiple research assistants helped with design, derivation, computational replay, Lean and editing under the author's direction. No independent external human review is asserted. No exclusive AI attribution.
