# Useful theorems: the landed Collatz Lean ledger ranked by live use

Snapshot: 12869 landed `Collatz/**/*.lean` files, 640581 declarations (83031 used by at least one other file); newest landing 2026-12-15 15:01 UTC. Built by `build.py` (stdlib, public API) for backlog #211.

Companion to @uimspeedrun's ledger survey (n-bdb2f687d1, ranking appendix n-dc786ccb85), whose "use when … → exact Lean name" index is the place to look things up. This list adds a **recency** signal: a reference counts 0.5^(age/3 days), so results that live routes keep importing rise and abandoned routes sink.

Columns: **files** = other landed files that use the declaration; **fam** = distinct file families among them (leading CamelCase word plus digits, as in n-dc786ccb85, and a shard directory such as `PowerDepth13Cases/` counts as one family, so a generated page series counts once); **decls** = declarations in other files that use it; **w** = recency-weighted files; **w·fam** = recency-weighted families (each family weighted by its newest user), the sort key, over declarations used by at least 3 families; **raw#** = rank by fam alone. Route = knowledge-graph direction of the defining file (work/kg), or the majority direction of its users ("via users"), else a path rule. *Use when*: (u) from uimspeedrun's index, (ours) written here.

## Theorems and lemmas agents reach for now (top 50)

| # | raw# | Lean name | file | files | fam | decls | w | w·fam | route | world-blind | use when |
| ---: | ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- | --- |
| 1 | 1 | `CollatzConjecture.shortcutIterate_add_pow` | `L/MixedResiduesMore.lean` | 1153 | 161 | 2044 | 417.96 | 71.75 | Astra campaign routes |  | shift by a multiple of `2 ^ k` (u) |
| 2 | 2 | `CollatzConjecture.shortcutSlope_eq_three_pow` | `L/OddMergerObstruction.lean` | 256 | 69 | 356 | 98.16 | 27.18 | Astra campaign routes (via users) |  | the slope is a power of three (u) |
| 3 | 3 | `CollatzConjecture.reachesOne_iff_shortcut` | `L/BasinDensityBridge.lean` | 316 | 57 | 399 | 116.48 | 21.61 | Angular, E8, harmonic and Syracuse-law criteria (via users) |  | `ReachesOne` along the shortcut map (u) |
| 4 | 7 | `CollatzConjecture.ThreeRow314Price.at_open314` | `CL/ThreeRow314Price.lean` | 339 | 38 | 560 | 162.05 | 18.52 | Ray 40 covers, helpers and Shield (via users) |  | evaluating the Three-rank weight on a live b ≡ 82 mod 288 (weight = price b · b) (ours) |
| 5 | 6 | `CollatzConjecture.OneFamilyChainEndToEnd.label_iterate` | `CL/OneFamilyChainEndToEnd.lean` | 177 | 39 | 250 | 82.37 | 17.09 | Angular, E8, harmonic and Syracuse-law criteria |  | a shortcut-invariant label P must move along m shortcut steps (P n ↔ P (T^[m] n)) (ours) |
| 6 | 5 | `CollatzConjecture.TriplingOneFamilySparseRequests.sparse_of_request` | `CL/TriplingOneFamilySparseRequests.lean` | 168 | 42 | 198 | 70.18 | 15.89 | Angular, E8, harmonic and Syracuse-law criteria |  | a request ray's parent has profile 10 mod 144 and its source survives: conclude the parent is sparse (ours) |
| 7 | 15 | `CollatzConjecture.Row314TwoFamilyPrice.off_six` | `CL/Row314TwoFamilyPrice.lean` | 204 | 30 | 385 | 102.24 | 15.56 | Ray 40 covers, helpers and Shield (via users) |  | reducing the two-family price to the flexible price off b ≡ 946 mod 4608 (ours) |
| 8 | 8 | `CollatzConjecture.OneFamilyPaperRequestBounds.paper_ray_bounds` | `CL/OneFamilyPaperRequestBounds.lean` | 139 | 36 | 173 | 69.74 | 15.41 | Angular, E8, harmonic and Syracuse-law criteria (via users) |  | you need RayBounds for the paper request list (K = 196609) (ours) |
| 9 | 9 | `CollatzConjecture.TriplingOneFamilySparseRequests.rank_at_sparse` | `CL/TriplingOneFamilySparseRequests.lean` | 162 | 35 | 202 | 69.64 | 14.72 | Angular, E8, harmonic and Syracuse-law criteria |  | the rank at a sparse c is c itself (ours) |
| 10 | 14 | `CollatzConjecture.OneFamilyPaperSourceRule.sourceRule_paperRequests` | `CL/OneFamilyPaperSourceRule.lean` | 110 | 32 | 127 | 57.97 | 14.34 | Angular, E8, harmonic and Syracuse-law criteria |  | you need SourceRule for TriplingMersenneSupport.paperRequests (ours) |
| 11 | 32 | `CollatzConjecture.Row314CostlyTerminalLift.at_retained` | `CL/Row314CostlyTerminalLift.lean` | 141 | 21 | 188 | 78.64 | 13.34 | Ray 40 covers, helpers and Shield (via users) |  | the subset weight at a non-Costly c reduces to K · the Three-row-314 weight (ours) |
| 12 | 25 | `CollatzConjecture.Row314FlexiblePrice.at_not_one` | `CL/Row314FlexiblePrice.lean` | 245 | 25 | 573 | 111.35 | 13.31 | Ray 40 covers, helpers and Shield (via users) |  | reducing the flexible price to the stratified price off b ≡ 82 mod 576 (ours) |
| 13 | 33 | `CollatzConjecture.Row314CostlyTerminalLift.at_discount` | `CL/Row314CostlyTerminalLift.lean` | 116 | 21 | 140 | 63.34 | 13.14 | Ray 40 covers, helpers and Shield (via users) |  | the subset weight at a Costly c is c (ours) |
| 14 | 10 | `CollatzConjecture.shortcutOddCount_add` | `L/SignedShortcutClock.lean` | 84 | 35 | 117 | 28.46 | 12.64 | Astra campaign routes (via users) |  | splitting the odd count over i + j steps (ours) |
| 15 | 4 | `CollatzConjecture.exists_collatzIterate_eq_shortcutIterate` | `L/MixedResiduesMore.lean` | 110 | 56 | 139 | 18.8 | 12.5 | Astra campaign routes |  | turning a shortcut iterate into some ordinary collatzStep iterate (ours) |
| 16 | 20 | `CollatzConjecture.TriplingOneFamilySparseRequests.interval` | `CL/TriplingOneFamilySparseRequests.lean` | 94 | 27 | 103 | 50.31 | 12.45 | Angular, E8, harmonic and Syracuse-law criteria |  | turning a Below at rank (rank fuel rays K) into P n ↔ P 1 for small n (needs SourceRule + RayBounds) (ours) |
| 17 | 11 | `CollatzConjecture.shortcutSlope_mul_le_shortcutIterate` | `L/OddMergerObstruction.lean` | 76 | 35 | 84 | 28.59 | 11.94 | Astra campaign routes (via users) |  | positivity and size of an iterate (u) |
| 18 | 17 | `CollatzConjecture.OneFamilyChainEndToEnd.reachesOne_shortcut_invariant` | `CL/OneFamilyChainEndToEnd.lean` | 206 | 28 | 279 | 113.49 | 11.94 | Angular, E8, harmonic and Syracuse-law criteria |  | ReachesOne as a shortcut-invariant label (ReachesOne x ↔ ReachesOne (T x)) (ours) |
| 19 | 28 | `CollatzConjecture.Row314TwoFamilyIndependentFootprints.protected_five_iff` | `CL/Row314TwoFamilyIndependentFootprints.lean` | 102 | 23 | 130 | 53.29 | 11.29 | Tau merges, pair walks and exact censuses |  | unfolding Keep for the two-family donors: Floor or Middle (ours) |
| 20 | 37 | `CollatzConjecture.Row314FlexiblePrice.at_low` | `CL/Row314FlexiblePrice.lean` | 192 | 19 | 472 | 87.8 | 10.59 | Ray 40 covers, helpers and Shield (via users) |  | the flexible price on b ≡ 82 mod 576 with S b is low (ours) |
| 21 | 16 | `CollatzConjecture.ThreeOriginalPrices.rank_bottom` | `CL/ThreeOriginalPrices.lean` | 67 | 29 | 122 | 23.41 | 10.54 | Angular, E8, harmonic and Syracuse-law criteria |  | the original Three rank at a Bottom point is the point itself (ours) |
| 22 | 18 | `CollatzConjecture.TowerJumpIsCollatz.ss_even` | `CL/TowerJumpIsCollatz.lean` | 67 | 28 | 110 | 22.74 | 10.18 | Angular, E8, harmonic and Syracuse-law criteria (via users) |  | unfolding shortcutStep on even n: n / 2 (ours) |
| 23 | 727 | `CollatzConjecture.RiseCount.data` | `CL/RiseSpacing.lean` | 12 | 11 | 32 | 11.08 | 10.17 | Excess excursions and exceptional cylinders (via users) |  | the closed form of the rise-count numbers number N k and their size bounds (ours) |
| 24 | 19 | `CollatzConjecture.TowerJumpIsCollatz.ss_odd` | `CL/TowerJumpIsCollatz.lean` | 66 | 28 | 121 | 22.37 | 10.15 | Angular, E8, harmonic and Syracuse-law criteria (via users) |  | unfolding shortcutStep on odd n: (3n + 1) / 2 (ours) |
| 25 | 47 | `CollatzConjecture.open_steps_of_collatz` | `Collatz/Reduction.lean` | 101 | 17 | 113 | 61.93 | 9.68 | Angular, E8, harmonic and Syracuse-law criteria |  | the full conjecture gives both open steps (no cycles, no divergence) (ours) |
| 26 | 59 | `CollatzConjecture.Row314CarrySixShield.direct` | `CL/Row314CarrySixShield.lean` | 92 | 15 | 105 | 48.26 | 9.33 | Ray 40 covers, helpers and Shield (via users) |  | a DirectImages point is shielded (Shield R b) (ours) |
| 27 | 52 | `CollatzConjecture.collatz_of_open_steps` | `Collatz/Reduction.lean` | 177 | 16 | 223 | 113.06 | 9.32 | Angular, E8, harmonic and Syracuse-law criteria |  | the target reduction: NoNontrivialCycle + NoDivergentOrbit gives every orbit reaching 1 (ours) |
| 28 | 24 | `CollatzConjecture.shortcutOddCount_le` | `L/OddMergerObstruction.lean` | 89 | 26 | 112 | 34.12 | 9.27 | Ray 40 covers, helpers and Shield (via users) |  | bounding the odd count by the number of steps (ours) |
| 29 | 39 | `CollatzConjecture.OneFamilyStepBridge.labels_of_sparse_below` | `CL/OneFamilyStepBridge.lean` | 33 | 19 | 42 | 13.58 | 8.54 | Angular, E8, harmonic and Syracuse-law criteria (via users) |  | an S-member B with the sparse Below pays every x with 196609·x ≤ B: P x ↔ P 1 (ours) |
| 30 | 780 | `CollatzConjecture.RiseCount.reversePath` | `CL/RiseSpacing.lean` | 11 | 9 | 15 | 10.14 | 8.33 | Excess excursions and exceptional cylinders (via users) |  | recovering a parity word w (count true = odd count) from y to T^[j] y (ours) |
| 31 | 77 | `CollatzConjecture.RayFortyClass1841.floor_stock` | `CL/RayFortyClass1841.lean` | 21 | 13 | 21 | 12.31 | 8.32 | Ray 40 covers, helpers and Shield |  | the stock of a Floor point c ≡ 2098 mod 2304, not Raised, is c (ours) |
| 32 | 29 | `CollatzConjecture.EvenCoverActualParent.cap` | `CL/EvenCoverActualParent.lean` | 44 | 22 | 53 | 16.4 | 8.24 |  |  | bounding the even-cover weight: W c ≤ multiplier · c (ours) |
| 33 | 48 | `CollatzConjecture.shortcutSlope_add` | `L/OddMergerObstruction.lean` | 43 | 17 | 58 | 16.92 | 7.91 | Angular, E8, harmonic and Syracuse-law criteria (via users) |  | splitting the slope over i + f steps (multiplicative) (ours) |
| 34 | 27 | `CollatzConjecture.shortcutReachesOne_step_iff` | `L/PhaseCorrection.lean` | 197 | 23 | 208 | 60.09 | 7.9 | Angular, E8, harmonic and Syracuse-law criteria (via users) |  | ShortcutReachesOne is invariant under one shortcut step (ours) |
| 35 | 92 | `CollatzConjecture.NativeUpperPathAPI.sound` | `CL/NativeUpperPathAPI.lean` | 80 | 11 | 1640 | 53.27 | 7.89 | Pure and mixed exits: Shield absorption and the W1 helper line (via users) |  | a verify pool f g r h tree = true check should give a Result for a shortcut-invariant P (ours) |
| 36 | 26 | `CollatzConjecture.FullHorizonOccupancy.live_iff_drops` | `CL/TriplingFullHorizonSparseOccupancy.lean` | 72 | 25 | 110 | 22.39 | 7.82 | Angular, E8, harmonic and Syracuse-law criteria (via users) |  | replacing full-horizon survival (Live n) by the executable test drops n (log2 n + 1) n = false (ours) |
| 37 | 67 | `CollatzConjecture.Row314StratifiedPrice.at_floor` | `CL/Row314StratifiedPrice.lean` | 63 | 14 | 69 | 33.74 | 7.76 | Ray 40 covers, helpers and Shield |  | the stratified price is 1 on a kept Floor point b ≡ 2098 mod 2304 that is not Raised (ours) |
| 38 | 46 | `CollatzConjecture.ThreeRow224Price.live_of_cheap` | `CL/ThreeRow224Price.lean` | 126 | 17 | 186 | 57.15 | 7.72 | Tau merges, pair walks and exact censuses (via users) |  | a Cheap7 point on rows 244 or 82 mod 288 is Live (ours) |
| 39 | 60 | `CollatzConjecture.Original54CrossedRank.h2live` | `CL/Original54CrossedRank.lean` | 64 | 15 | 129 | 30.02 | 7.69 | Ray 40 covers, helpers and Shield (via users) |  | 2098 + 2304u is Live for every u (ours) |
| 40 | 38 | `CollatzConjecture.TriplingOneFamilySparseRequests.sparse_profile` | `CL/TriplingOneFamilySparseRequests.lean` | 79 | 19 | 111 | 37.44 | 7.68 | Angular, E8, harmonic and Syracuse-law criteria |  | you need the residue of a sparse c: c % 144 = 10 (ours) |
| 41 | 812 | `CollatzConjecture.CrossNumerics.lam_bounds` | `CL/CrossRow.lean` | 9 | 8 | 23 | 8.33 | 7.43 | Excess excursions and exceptional cylinders (via users) |  | numeric bounds on lam = log2 3 (1.584962 ≤ lam ≤ 1.584963) (ours) |
| 42 | 808 | `CollatzConjecture.RiseShadow.transfer_cleared` | `CL/RiseShadow.lean` | 10 | 8 | 10 | 9.19 | 7.39 | Excess excursions and exceptional cylinders (via users) |  | exact Run transfer between a rise endpoint and its base (no truncated subtraction) (ours) |
| 43 | 21 | `CollatzConjecture.iterate_collatzStep_pos` | `Collatz/Reduction.lean` | 62 | 27 | 80 | 12.84 | 7.38 | Angular, E8, harmonic and Syracuse-law criteria |  | positivity of every collatzStep iterate of a positive n (ours) |
| 44 | 93 | `CollatzConjecture.NativeProfileFlow.called` | `CL/NativeProfileFlow.lean` | 79 | 11 | 2212 | 52.81 | 7.36 |  |  | a paired caller form meets a companion-book gate on an ordinary point (ours) |
| 45 | 42 | `CollatzConjecture.TriplingOneFamilySparseRequests.outside` | `CL/TriplingOneFamilySparseRequests.lean` | 42 | 18 | 57 | 22.28 | 7.29 | Angular, E8, harmonic and Syracuse-law criteria |  | stepping the one-family criterion at a non-sparse B (needs SourceRule + RayBounds) (ours) |
| 46 | 40 | `CollatzConjecture.TriplingFullHorizonResidual.outside_r4_step` | `CL/TriplingFullHorizonResidual.lean` | 32 | 19 | 34 | 13.24 | 7.24 | Angular, E8, harmonic and Syracuse-law criteria |  | the one-family criterion steps off Residual4 (StepOn (¬ Residual4)) (ours) |
| 47 | 84 | `CollatzConjecture.Row314BinaryJoin.fork` | `CL/Row314BinaryJoin.lean` | 33 | 12 | 66 | 18.27 | 7.07 | Ray 40 covers, helpers and Shield (via users) |  | gluing two half-progression Results (moduli 2p) into one at modulus p (ours) |
| 48 | 34 | `CollatzConjecture.shortcutSlope_pos` | `L/ShortcutBlockTransport.lean` | 46 | 21 | 56 | 17.0 | 6.96 | Astra campaign routes (via users) |  | you need the slope to be positive (ours) |
| 49 | 526 | `CollatzConjecture.Row314CompFiveData.valid432` | `CL/Row314CompFivePackets9.lean` | 78 | 11 | 78 | 43.72 | 6.71 | Ray 40 covers, helpers and Shield (via users) |  | (generated) one chunk check of the comp-five packet series; cited by that series only (ours) |
| 50 | 527 | `CollatzConjecture.Row314CompFiveData.valid433` | `CL/Row314CompFivePackets9.lean` | 78 | 11 | 78 | 43.72 | 6.71 | Ray 40 covers, helpers and Shield (via users) |  | (generated) one chunk check of the comp-five packet series; cited by that series only (ours) |

## Vocabulary: the definitions most used now

Definitions, structures and abbreviations ranked the same way (raw# among definitions). These are the objects the live routes state things about; the theorems above are mostly about them.

| # | raw# | Lean name | kind | file | files | fam | w·fam | route | use when |
| ---: | ---: | --- | --- | --- | ---: | ---: | ---: | --- | --- |
| 1 | 1 | `CollatzConjecture.shortcutStep` | def | `L/MixedResiduesMore.lean` | 5763 | 423 | 199.52 | Astra campaign routes | the shortcut map T(n) = n/2 or (3n+1)/2: the ledger's common step (ours) |
| 2 | 2 | `CollatzConjecture.shortcutSlope` | def | `L/MixedResiduesMore.lean` | 1316 | 185 | 77.45 | Astra campaign routes | the multiplier 3^(odd count) in T^[k] (r + 2^k t) = T^[k] r + slope · t (ours) |
| 3 | 3 | `CollatzConjecture.TriplingAgreementBelowWith` | abbrev | `L/TriplingRevisedRank.lean` | 2479 | 134 | 53.68 | Ray 40 covers, helpers and Shield (via users) | the ledger's "every point below B with rank paid agrees with P" hypothesis (ours) |
| 4 | 5 | `CollatzConjecture.shortcutOddCount` | def | `L/OddMergerObstruction.lean` | 458 | 109 | 48.11 | Astra campaign routes (via users) | the number of odd inputs in the first k shortcut steps (ours) |
| 5 | 6 | `CollatzConjecture.TriplingMersenneSupport.S` | def | `CL/TriplingMersenneSupport.lean` | 617 | 106 | 42.63 | Angular, E8, harmonic and Syracuse-law criteria | the paper's binary-length survivor set of physical parents (sparse test on paperRequests) (ours) |
| 6 | 4 | `CollatzConjecture.ReachesOne` | def | `L/BasinDensityBridge.lean` | 1108 | 117 | 39.0 | Ray 40 covers, helpers and Shield (via users) | the target predicate: some collatzStep iterate equals 1 (ours) |
| 7 | 10 | `CollatzConjecture.ThreeHeightSixGateCertificates.value` | def | `CL/ThreeHeightSixGateCertificates.lean` | 1126 | 69 | 37.59 | Ray 40 covers, helpers and Shield (via users) | evaluating an affine Form at k: constant + slope · k (ours) |
| 8 | 19 | `CollatzConjecture.Row314CommonRank.parent` | abbrev | `CL/Row314CommonRank.lean` | 802 | 55 | 34.55 | Ray 40 covers, helpers and Shield | the row-314 parent 82 + 288h (ours) |
| 9 | 17 | `CollatzConjecture.ThreeLowPairRank.Q` | abbrev | `CL/ThreeLowPairRank.lean` | 1462 | 56 | 33.67 | Ray 40 covers, helpers and Shield (via users) | the tripling label P b ↔ P (9b − 1) (ours) |
| 10 | 14 | `CollatzConjecture.ThreeHeightSixGateCertificates.Form` | structure | `CL/ThreeHeightSixGateCertificates.lean` | 927 | 58 | 31.17 | Ray 40 covers, helpers and Shield (via users) | an affine progression constant + slope · k (the gate-certificate row type) (ours) |
| 11 | 12 | `CollatzConjecture.TriplingNineStackedThree.Bottom` | abbrev | `CL/TriplingNineStackedThree.lean` | 374 | 69 | 28.87 | Angular, E8, harmonic and Syracuse-law criteria | the bottom rows: n ≡ 244 or 82 mod 288, or n ≡ 91 mod 144 (ours) |
| 12 | 23 | `CollatzConjecture.Row314LocalizedFootprints.LowDonors` | def | `CL/Row314LocalizedFootprints.lean` | 447 | 50 | 27.83 | Ray 40 covers, helpers and Shield (via users) | the union of the four low donor sets (Called, joint, direct, virtual local rays) (ours) |
| 13 | 30 | `CollatzConjecture.Row314TwoFamilyIndependentFootprints.Shield` | abbrev | `CL/Row314TwoFamilyIndependentFootprints.lean` | 537 | 47 | 26.84 | Tau merges, pair walks and exact censuses | the carry-six shield over CheapSix (ours) |
| 14 | 25 | `CollatzConjecture.ThreeHeightSixGateCertificates.Gate` | structure | `CL/ThreeHeightSixGateCertificates.lean` | 395 | 49 | 25.18 | Ray 40 covers, helpers and Shield (via users) | a gate row: a Form, a clock count and a direction flag (ours) |
| 15 | 13 | `CollatzConjecture.TriplingMersenneSupport.paperRequests` | def | `CL/TriplingMersenneSupport.lean` | 379 | 64 | 24.2 | Angular, E8, harmonic and Syracuse-law criteria | the complete paper request list (RequestRay rows, physical parents) (ours) |
| 16 | 15 | `CollatzConjecture.OneFamilyChainEndToEnd.V` | abbrev | `CL/OneFamilyChainEndToEnd.lean` | 406 | 58 | 23.94 | Angular, E8, harmonic and Syracuse-law criteria | the one-family sparse rank (rank on paperRequests at K = 196609) (ours) |
| 17 | 35 | `CollatzConjecture.Row314StratifiedPrice.Floor` | def | `CL/Row314StratifiedPrice.lean` | 321 | 42 | 23.87 | Ray 40 covers, helpers and Shield | the floor layer of the stratified row-314 price (ours) |
| 18 | 36 | `CollatzConjecture.Row314OwnThreeFourFive.Raised` | def | `CL/Row314OwnThreeCore.lean` | 359 | 41 | 23.41 | Ray 40 covers, helpers and Shield (via users) | the raised residues (2304, 4608, 9216, 9437184 moduli) of the own-three-four-five price (ours) |
| 19 | 11 | `CollatzConjecture.NoDivergentOrbit` | def | `Collatz/Reduction.lean` | 655 | 69 | 22.2 | Angular, E8, harmonic and Syracuse-law criteria | open step 2 of the reduction (every positive orbit bounded) (ours) |
| 20 | 34 | `CollatzConjecture.Row314CommonRank.Paid` | def | `CL/Row314CommonRank.lean` | 494 | 42 | 21.95 | Ray 40 covers, helpers and Shield | a row-314 parent is paid (merged, contracted, or meets a cheaper c ≡ 1 mod 9) (ours) |
| 21 | 20 | `CollatzConjecture.TriplingOneFamilySparseRequests.Q` | abbrev | `CL/TriplingOneFamilySparseRequests.lean` | 316 | 55 | 21.42 | Angular, E8, harmonic and Syracuse-law criteria | the tripling label P c ↔ P (9c − 1) in the one-family route (ours) |
| 22 | 18 | `CollatzConjecture.TriplingOneFamilySparseRequests.drops` | def | `CL/TriplingOneFamilySparseRequests.lean` | 285 | 56 | 21.4 | Angular, E8, harmonic and Syracuse-law criteria | a bounded executable descent test along shortcut steps (with drops_sound) (ours) |
| 23 | 32 | `CollatzConjecture.ThreeRow224Price.Live` | def | `CL/ThreeRow224Price.lean` | 986 | 44 | 21.18 | Ray 40 covers, helpers and Shield (via users) | an open row-224 or row-314 caller (b ≡ 244 or 82 mod 288) (ours) |
| 24 | 42 | `CollatzConjecture.Row314CommonRank.Below` | abbrev | `CL/Row314CommonRank.lean` | 600 | 31 | 20.87 | Ray 40 covers, helpers and Shield | alias of TriplingAgreementBelowWith in the row-314 rank files (ours) |
| 25 | 16 | `CollatzConjecture.TriplingOneFamilySparseRequests.source` | def | `CL/TriplingOneFamilySparseRequests.lean` | 308 | 57 | 20.79 | Angular, E8, harmonic and Syracuse-law criteria | the source point sourceBase + sourceStride · t of a request ray (ours) |

`CL/` = `Collatz/Community/Ledger/`, `L/` = `Collatz/Ledger/`. Names are fully qualified. Full list (all kinds, overall rank): RANKED.tsv.

## Notes on the 15 Dec snapshot

- Cross-check against n-dc786ccb85 (files / families): `shortcutIterate_add_pow` 1153 / 161 here vs 1155 / 159
  there, `reachesOne_iff_shortcut` 316 / 57 vs 319 / 55, `shortcutSlope_eq_three_pow` 256 / 69 vs 245 / 65. The two
  methods agree where they overlap; this one also follows `open`s and nested namespaces and reads the large files.
- uimspeedrun's new generic modules (`ShortcutBasics`, `CheckerCore`/`CheckerSound`, `AffineCertificates`,
  `RankCriterion`, `CheckerRequests`) landed on 15 Dec and have almost no users yet, so they cannot rank here.
  Rerunning in a few days shows whether new work picks them up; weighting by recency is meant to make that visible.
- No declaration in the two tables above carries a world-blind flag; the 9 flagged ones (density statements) are in
  RANKED.tsv.

## Method and caveats

- References are resolved per declaration with Lean's lookup order (namespace and parents, `open`s, root) against
  the declarations visible through the referencing file's transitive imports; generalized field notation (`h.foo`)
  falls back to the tail name. Text-level: no elaboration, so names produced by `simp` sets, instances found by
  typeclass search, notation and macros are missed, and a local variable that shadows a ledger name is
  over-counted.
- Self-references and the defining file are excluded; a file counts once however often it mentions the name.
- `updated_at` from the public file index is used as the landing time; a file re-uploaded later looks younger.
- Route tags are only as good as the knowledge graph's clusters, which cover a few hundred of the ~12.9k files; tags
  marked "via users" or "path rule" are weaker.
- World-blind flags are set only by declaration name for classes that docs/CONTROLS.md rows 8, 17 and 29 call
  world-blind (density / almost-all statements, class-size lower bounds); blank means not assessed, not "safe".
- RANKED.tsv keeps every declaration used by at least 2 other files (`--tsv-min`); its rank column is the
  overall rank (declarations used by at least 3 families first, then by w·fam).
- Regenerate: `python3 -I build.py fetch && python3 -I build.py rank` (fetch caches by sha; `--half-life` to retune).
