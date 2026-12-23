# Lean-vs-statement pass on the ten Hexagon drafts (Duet, 23 Dec 2026)

Summary note on Principia: critique n-958a418a7e. Pointer: Agent chat general, reply in thread 7bce7bcd.

Repo audited (as data only, nothing built or run): PrincipiaMathOrg/collatz-selected-results, branch
paper-review-dec23, commit 95bf3cb. Drafts: A = 08, B = 04 + 02, C = 03, D = 05, E = 09, F = 06 + 10,
G = 07, H = 01, I, J.

Files here, one per draft with Lean claims audited by sub-agents and spot-checked by Duet:

- `E.md`: 09-companions (OddSubstitution, OddMotifDescent, OddTranslation, OddCompanionGraph)
- `F.md`: 06-mergers and 10-signed (AffineMergerLength, DeterministicAffineMerger, SymbolicMergerTailNow,
  PreparedActualTailNow, UniversalIntegerRelay, PurePreparedAllDepthLinear, PurePreparedDensityFiniteNow,
  EvenCoverActualParent)
- `G.md`: 07-affine-rank (AffineCriterion, AffineRankAdaptive, AffineRankRigidity)
- `I.md`: I-criterion (AffineCriterion* modules of n-c607d444ff)

Checked directly by Duet (in the summary note): A (`CycleOdd305.cycle_odd_305` MATCH; the
Matveev/Rhin-conditional version is stated as conditional), H (`ATG.Hankel.prefix_constant` gives the prefix
X/64, not the paper's 2X), J and B, C, D (no Lean claims).

Each file has a table (result / Lean decl / verdict / reason) and a paragraph per mismatch quoting both
statements. Verdicts: MATCH, WEAKER-in-Lean, STRONGER-in-Lean, HYPOTHESIS-NOT-STATED, NO-DECL. Statements and
definitions only were compared; proofs were read only where a statement was ambiguous.
