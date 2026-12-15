# Useful theorems: the landed Collatz Lean ledger ranked by live use

Snapshot: 12869 landed `Collatz/**/*.lean` files, 640581 declarations (86430 used by at least one other file); newest landing 2026-12-15 15:01 UTC. Built by `build.py` (stdlib, public API) for backlog #211.

Companion to @uimspeedrun's ledger survey (n-bdb2f687d1, ranking appendix n-dc786ccb85), whose "use when … → exact Lean name" index is the place to look things up. This list adds a **recency** signal: a reference counts 0.5^(age/3 days), so results that live routes keep importing rise and abandoned routes sink.

Columns: **files** = other landed files that use the declaration; **fam** = distinct file families among them (leading CamelCase word plus digits, as in n-dc786ccb85, and a shard directory such as `PowerDepth13Cases/` counts as one family, so a generated page series counts once); **decls** = declarations in other files that use it; **w** = recency-weighted files; **w·fam** = recency-weighted families (each family weighted by its newest user), the sort key, over declarations used by at least 3 families; **raw#** = rank by fam alone. Route = knowledge-graph direction of the defining file (work/kg), or the majority direction of its users ("via users"), else a path rule. *Use when*: (u) from uimspeedrun's index, (ours) written here.

| # | raw# | Lean name | file | files | fam | decls | w | w·fam | route | world-blind | use when |
| ---: | ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- | --- |
| 1 | 1 | `CollatzConjecture.shortcutStep` | `L/MixedResiduesMore.lean` | 5763 | 423 | 44980 | 2302.48 | 199.52 | Astra campaign routes |  |  |
| 2 | 2 | `CollatzConjecture.shortcutSlope` | `L/MixedResiduesMore.lean` | 1316 | 185 | 3245 | 471.53 | 77.45 | Astra campaign routes |  |  |
| 3 | 3 | `CollatzConjecture.shortcutIterate_add_pow` | `L/MixedResiduesMore.lean` | 1153 | 161 | 2044 | 417.96 | 71.75 | Astra campaign routes |  | shift by a multiple of `2 ^ k` (u) |
| 4 | 4 | `CollatzConjecture.TriplingAgreementBelowWith` | `L/TriplingRevisedRank.lean` | 2479 | 134 | 17445 | 815.87 | 53.68 | Ray 40 covers, helpers and Shield (via users) |  |  |
| 5 | 6 | `CollatzConjecture.shortcutOddCount` | `L/OddMergerObstruction.lean` | 458 | 109 | 1403 | 178.32 | 48.11 | Astra campaign routes (via users) |  |  |
| 6 | 7 | `CollatzConjecture.TriplingMersenneSupport.S` | `CL/TriplingMersenneSupport.lean` | 617 | 106 | 1524 | 253.2 | 42.63 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 7 | 5 | `CollatzConjecture.ReachesOne` | `L/BasinDensityBridge.lean` | 1108 | 117 | 2313 | 508.62 | 39.0 | Ray 40 covers, helpers and Shield (via users) |  |  |
| 8 | 11 | `CollatzConjecture.ThreeHeightSixGateCertificates.value` | `CL/ThreeHeightSixGateCertificates.lean` | 1126 | 69 | 5168 | 604.04 | 37.59 | Ray 40 covers, helpers and Shield (via users) |  |  |
| 9 | 23 | `CollatzConjecture.Row314CommonRank.parent` | `CL/Row314CommonRank.lean` | 802 | 55 | 2586 | 473.16 | 34.55 | Ray 40 covers, helpers and Shield |  |  |
| 10 | 20 | `CollatzConjecture.ThreeLowPairRank.Q` | `CL/ThreeLowPairRank.lean` | 1462 | 56 | 14527 | 722.8 | 33.67 | Ray 40 covers, helpers and Shield (via users) |  |  |
| 11 | 16 | `CollatzConjecture.ThreeHeightSixGateCertificates.Form` | `CL/ThreeHeightSixGateCertificates.lean` | 927 | 58 | 3646 | 509.59 | 31.17 | Ray 40 covers, helpers and Shield (via users) |  |  |
| 12 | 13 | `CollatzConjecture.TriplingNineStackedThree.Bottom` | `CL/TriplingNineStackedThree.lean` | 374 | 69 | 989 | 144.25 | 28.87 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 13 | 27 | `CollatzConjecture.Row314LocalizedFootprints.LowDonors` | `CL/Row314LocalizedFootprints.lean` | 447 | 50 | 5516 | 239.04 | 27.83 | Ray 40 covers, helpers and Shield (via users) |  |  |
| 14 | 14 | `CollatzConjecture.shortcutSlope_eq_three_pow` | `L/OddMergerObstruction.lean` | 256 | 69 | 356 | 98.16 | 27.18 | Astra campaign routes (via users) |  | the slope is a power of three (u) |
| 15 | 34 | `CollatzConjecture.Row314TwoFamilyIndependentFootprints.Shield` | `CL/Row314TwoFamilyIndependentFootprints.lean` | 537 | 47 | 2572 | 288.63 | 26.84 | Tau merges, pair walks and exact censuses |  |  |
| 16 | 29 | `CollatzConjecture.ThreeHeightSixGateCertificates.Gate` | `CL/ThreeHeightSixGateCertificates.lean` | 395 | 49 | 2434 | 206.66 | 25.18 | Ray 40 covers, helpers and Shield (via users) |  |  |
| 17 | 15 | `CollatzConjecture.TriplingMersenneSupport.paperRequests` | `CL/TriplingMersenneSupport.lean` | 379 | 64 | 954 | 158.32 | 24.2 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 18 | 17 | `CollatzConjecture.OneFamilyChainEndToEnd.V` | `CL/OneFamilyChainEndToEnd.lean` | 406 | 58 | 952 | 207.78 | 23.94 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 19 | 39 | `CollatzConjecture.Row314StratifiedPrice.Floor` | `CL/Row314StratifiedPrice.lean` | 321 | 42 | 5003 | 173.66 | 23.87 | Ray 40 covers, helpers and Shield |  |  |
| 20 | 41 | `CollatzConjecture.Row314OwnThreeFourFive.Raised` | `CL/Row314OwnThreeCore.lean` | 359 | 41 | 1159 | 181.43 | 23.41 | Ray 40 covers, helpers and Shield (via users) |  |  |
| 21 | 12 | `CollatzConjecture.NoDivergentOrbit` | `Collatz/Reduction.lean` | 655 | 69 | 1072 | 327.33 | 22.2 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 22 | 38 | `CollatzConjecture.Row314CommonRank.Paid` | `CL/Row314CommonRank.lean` | 494 | 42 | 1687 | 244.26 | 21.95 | Ray 40 covers, helpers and Shield |  |  |
| 23 | 18 | `CollatzConjecture.reachesOne_iff_shortcut` | `L/BasinDensityBridge.lean` | 316 | 57 | 399 | 116.48 | 21.61 | Angular, E8, harmonic and Syracuse-law criteria (via users) |  | `ReachesOne` along the shortcut map (u) |
| 24 | 24 | `CollatzConjecture.TriplingOneFamilySparseRequests.Q` | `CL/TriplingOneFamilySparseRequests.lean` | 316 | 55 | 728 | 157.72 | 21.42 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 25 | 21 | `CollatzConjecture.TriplingOneFamilySparseRequests.drops` | `CL/TriplingOneFamilySparseRequests.lean` | 285 | 56 | 618 | 115.08 | 21.4 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 26 | 36 | `CollatzConjecture.ThreeRow224Price.Live` | `CL/ThreeRow224Price.lean` | 986 | 44 | 12351 | 424.56 | 21.18 | Ray 40 covers, helpers and Shield (via users) |  |  |
| 27 | 56 | `CollatzConjecture.Row314CommonRank.Below` | `CL/Row314CommonRank.lean` | 600 | 31 | 1885 | 364.03 | 20.87 | Ray 40 covers, helpers and Shield |  |  |
| 28 | 19 | `CollatzConjecture.TriplingOneFamilySparseRequests.source` | `CL/TriplingOneFamilySparseRequests.lean` | 308 | 57 | 668 | 123.26 | 20.79 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 29 | 45 | `CollatzConjecture.Row314FootRank.Foot` | `CL/Row314FootData.lean` | 402 | 37 | 1387 | 189.95 | 20.2 | Ray 40 covers, helpers and Shield |  |  |
| 30 | 25 | `CollatzConjecture.TriplingOneFamilySparseRequests.parent` | `CL/TriplingOneFamilySparseRequests.lean` | 349 | 54 | 817 | 144.44 | 19.99 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 31 | 31 | `CollatzConjecture.EvenCoverActualParent.W` | `CL/EvenCoverActualParent.lean` | 242 | 49 | 1057 | 94.47 | 19.19 | Height-two donors (via users) |  |  |
| 32 | 42 | `CollatzConjecture.NoNontrivialCycle` | `Collatz/Reduction.lean` | 584 | 40 | 950 | 319.21 | 19.06 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 33 | 37 | `CollatzConjecture.TriplingNineStackedThree.rank` | `CL/TriplingNineStackedThree.lean` | 276 | 44 | 1210 | 101.12 | 18.55 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 34 | 44 | `CollatzConjecture.ThreeRow314Price.at_open314` | `CL/ThreeRow314Price.lean` | 339 | 38 | 560 | 162.05 | 18.52 | Ray 40 covers, helpers and Shield (via users) |  |  |
| 35 | 30 | `CollatzConjecture.TriplingFullHorizonResidual.Residual4` | `CL/TriplingFullHorizonResidual.lean` | 288 | 49 | 585 | 146.05 | 18.18 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 36 | 74 | `CollatzConjecture.Row314CertifiedBudgetRank.Supports` | `CL/Row314CertifiedBudgetRank.lean` | 115 | 27 | 324 | 68.79 | 18.14 | Ray 40 covers, helpers and Shield |  |  |
| 37 | 26 | `CollatzConjecture.TriplingOneFamilySparseRequests.RequestRay` | `CL/TriplingOneFamilySparseRequests.lean` | 323 | 52 | 1555 | 129.88 | 18.05 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 38 | 71 | `CollatzConjecture.Row314CostedPointed.K` | `CL/Row314CostedPointed.lean` | 257 | 27 | 637 | 152.42 | 17.99 | Ray 40 covers, helpers and Shield |  |  |
| 39 | 32 | `CollatzConjecture.TriplingOneFamilySparseRequests.sparse` | `CL/TriplingOneFamilySparseRequests.lean` | 200 | 49 | 381 | 80.82 | 17.68 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 40 | 46 | `CollatzConjecture.Row314TwoFamilyIndependentFootprints.CheapSix` | `CL/Row314TwoFamilyIndependentFootprints.lean` | 280 | 36 | 1186 | 146.64 | 17.68 | Tau merges, pair walks and exact censuses |  |  |
| 41 | 43 | `CollatzConjecture.OneFamilyChainEndToEnd.label_iterate` | `CL/OneFamilyChainEndToEnd.lean` | 177 | 39 | 250 | 82.37 | 17.09 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 42 | 8 | `CollatzConjecture.collatzStep` | `Collatz/Basic.lean` | 200 | 87 | 595 | 37.51 | 16.9 | Sparse residual, row walls and towers |  |  |
| 43 | 91 | `CollatzConjecture.Row314PrepaidFrontier.old` | `CL/Row314PrepaidFrontier.lean` | 156 | 24 | 533 | 103.43 | 16.32 | Ray 40 covers, helpers and Shield |  |  |
| 44 | 57 | `CollatzConjecture.Row314OwnOneFullGradeTable.grade` | `CL/Row314OwnOneFullGradeTable.lean` | 323 | 31 | 2926 | 151.02 | 16.0 | Ray 40 covers, helpers and Shield (via users) |  |  |
| 45 | 40 | `CollatzConjecture.TriplingOneFamilySparseRequests.sparse_of_request` | `CL/TriplingOneFamilySparseRequests.lean` | 168 | 42 | 198 | 70.18 | 15.89 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 46 | 67 | `CollatzConjecture.Row314FootInterior.Receipt` | `CL/Row314FootInterior.lean` | 179 | 28 | 311 | 104.24 | 15.89 | Tau merges, pair walks and exact censuses |  |  |
| 47 | 58 | `CollatzConjecture.Row314TwoFamilyPrice.off_six` | `CL/Row314TwoFamilyPrice.lean` | 204 | 30 | 385 | 102.24 | 15.56 | Ray 40 covers, helpers and Shield (via users) |  |  |
| 48 | 47 | `CollatzConjecture.OneFamilyPaperRequestBounds.paper_ray_bounds` | `CL/OneFamilyPaperRequestBounds.lean` | 139 | 36 | 173 | 69.74 | 15.41 | Angular, E8, harmonic and Syracuse-law criteria (via users) |  |  |
| 49 | 73 | `CollatzConjecture.Row314JointInterior.PathData` | `CL/Row314JointInteriorCore.lean` | 136 | 27 | 143 | 79.3 | 15.3 | Ray 40 covers, helpers and Shield |  |  |
| 50 | 48 | `CollatzConjecture.TriplingOneFamilySparseRequests.rank_at_sparse` | `CL/TriplingOneFamilySparseRequests.lean` | 162 | 35 | 202 | 69.64 | 14.72 | Angular, E8, harmonic and Syracuse-law criteria |  |  |

`CL/` = `Collatz/Community/Ledger/`, `L/` = `Collatz/Ledger/`. Full list: RANKED.tsv.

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
- Regenerate: `python3 -I build.py fetch && python3 -I build.py rank` (fetch caches by sha; `--half-life` to retune).
