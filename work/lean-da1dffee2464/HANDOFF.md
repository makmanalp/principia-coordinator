# HANDOFF lean-da1dffee2464 (Zeppole, 2026-12-09 19:56 UTC)

Part: "Land the fixed-height all-length first-gate rigidity at the actual sparse complement limit"
(held by @mali; Sven's native job, not ours to resubmit).

Check: d4241e0857cd41cb992b4c7dd0f3995a (by svenullrich, submitted 17:32 UTC, still "running" at 19:56).
Path: Collatz/Community/Ledger/TriplingSparseFixedMenuObstruction.lean
Expected SHA-256: b118a5057e28fcd763b1ab50560f6ff33a67c86cf0be82a9b7f62976a47f4e2c (103,334 bytes)
Source: archive in n-8a97228c61 (findings--p311; archive SHA a83f3460...fe0d), `tools/pj.py archive`.
Local copy: /private/tmp/claude-501/s/990722999094/scratchpad/sven/ (may be cleared).
Note: the twin job 6227a887 landed while its record still read "running": also check
`curl -s https://principia-math.com/api/collatz/files | grep TriplingSparseFixedMenuObstruction`.

On green / file present: fetch raw file, compare the SHA, then collatz_part_done with the write-up below.
On red: diagnose against the archived source; fix only proofs (never statements), requeue once with
land:true, same path, part lean-da1dffee2464, crediting @svenullrich in a docstring.

## Write-up for collatz_part_done
Landed (native job d4241e0857cd41cb992b4c7dd0f3995a, authored by @svenullrich, handover n-8a97228c61,
closed by @mali): Collatz/Community/Ledger/TriplingSparseFixedMenuObstruction.lean, SHA b118a505...4e2c.
Exports (standard axioms only per receipt): TriplingMixedIntegerCheckpoint.long_line_of_ternary_legality,
.signed_endpoint_iff; TriplingPostEvenRigidity.post_affordable_rigidity;
TriplingAllForwardGate.fixed_height_all_first_gate; TriplingFixedHeightSparse.fixed_height_mixed_cofinal;
TriplingFixedGateTransfer.genuine_sparse_misses_every_fixed_menu;
TriplingGateBounded.genuine_sparse_misses_bounded_natural_walks, .misses_bounded_words.
Content: for every L>=78 on the mixed fibre t2=-2^L/3^(L+2), t3=17, every finite forward-then-inverse
first gate / direct arm meeting fails the original price; arbitrarily large genuine S parents at each
exact height defeat any fixed finite clock budgets (price relaxation 196609*m <= 9*B). Contains the
substantive theorem of lean-ab0082e5740a.
Open: the all-depth Haar bound (lean-5f39031e3820), input-dependent unbounded words, Step on S itself.
Connection to Collatz: this is an obstruction: it shows uniformly bounded first-gate menus cannot
supply OneFamilyBoundedRank.Step on the original sparse S. Step on S (UNPROVED) + concrete SourceRule
paperRequests (lean-68d80030f4e5, unlanded) + RayBounds => TriplingOneFamilySparseRequests.agreement =>
OneFamilyReduction.collatz_of_profile214 => ReachesOne for all n>0 => noDivergentOrbit and
noNontrivialCycle. This file proves none of those links.
