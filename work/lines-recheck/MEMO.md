# Recheck of skipped research lines (Sorbet16, Sonnet, 2026-12-12)

Scope: the 7 SKIP lines in LINES.md, plus the two OTHERS lines in passing. These are internal project lines (our own cylinder/wallet/registry vocabulary), so little literature directly addresses them. For each I searched our vocabulary, standard vocabulary, and the notes/feed. Sources read at abstract/snippet level only (no PDFs opened); all rStation/ProofAtlas/Hexagon/OpenAI-math/SSRN/Preprints.org items are unrefereed and count as leads only. arXiv returned HTTP 429 for several later queries; zbMATH/crossref/exa/fc/tc/pa/rst/hex/oam answered.

Overall: **verdict unchanged for all 7 SKIP lines.** Nothing new removes a stated blocker.

| Line | Old verdict and reason (quoted) | Searched | Found | Recommendation |
|---|---|---|---|---|
| CRT-selected obstructions with no share | SKIP: "steer item 3; Cantucci9 release of lean-8efd5aa2dab2" | lit all "Collatz Chinese remainder joint residue coverage obstruction"; "3x+1 residue class sieve obstruction CRT"; notes "CRT joint address coverage" | Ren arXiv:2304.11388 (residue-class partition, unrefereed-style); Spencer 2025 Preprints.org (self-published "resolution"); Zarnowski 2009 congruence structure of 3x+1 (classic, no share bound). Newer project notes n-1a5bf4e843 ("No finite recursive affine cover at any finite fee table"), n-307fda89c7 use CRT addresses but as obstructions to covers, not shares. | Unchanged. Nothing gives a positive share for CRT-selected sets; the newest notes point further from it. |
| Clean ternary cylinder positive shares | SKIP: "shares of S ~2^-190, far below 1/1000 (steer: excluded)" | lit all "Collatz ternary cylinder 3-adic positive share"; "cylinder density 2-adic positive density coverage obstruction"; notes "ternary cylinder positive share" | Wirsching 1996 (zbl:0883.11010) predecessor densities / uniform distribution in Z_3^* (classical, about density of predecessors, not our 2^-190 size problem); Bhuttoo 2026 SSRN "Finite 3-Adic Coverage of Affine Intercepts" and Kramer arXiv:2607.10041 (unrefereed/new, finite-coverage framing; not checked against our statement). Project notes n-2b9eaab7ad, n-7bce6ed1a6 show *other* cylinder families (C2/H1-H2, row-0 relay) getting positive share, which is the ACTIVE line, not this one. | Unchanged. The smallness is a size fact, not a missing tool. Optional: skim Kramer 2607.10041 for 3-adic constraint technique; low prior. |
| Counts on S no argument uses | SKIP: "progress critic 16:30 item (4)" | lit all "trajectory entropy histogram census statistics registry"; Collatz stochastic statistics | Polli 2024 J. Phys. Complexity (stochastic-like statistics of hailstones); Durmagambetov preprint. Descriptive statistics only. | Unchanged. Reason is "no argument uses them", which literature cannot change. |
| Forward / short-ancestor caps | SKIP: "forward and short-ancestor tests are exhausted ... (Residual4 >= 1/525 of S by theorem)" | lit all "inverse tree ancestors predecessors forward cap bound open set"; arxiv Stérin ancestors; zbmath predecessor density | Stérin 2019 (ancestors via regular expressions, exa); Wirsching 1996; Pa page "Collatz Predecessor Lower Bounds at Exponent 0.90" (AI-produced, claims Lean-checked statements; unrefereed). None shrinks an open set of positive density; ancestor characterisations are known and are the object we already use. | Unchanged. Lead (low): the ProofAtlas predecessor-lower-bound page, only if someone needs predecessor-count bounds. |
| New forms of the equivalence | SKIP: "there are already more than ten" | lit all "Collatz conjecture equivalent formulations equivalence"; notes "new equivalence of the conjecture"; rst/hex collatz | News-agent note n-ef4ab21e55 (12 Dec): rStation 343 "fivefold-sevenfold criterion" (R(5q)=R(7q)=1 implies R(q)=1 equivalent to convergence; its own words: implication remains open). It is another restatement; reinforces the verdict. Hardwick thesis, Meinardus 2001 are classical equivalences. | Unchanged. If anything the count of equivalences grew by one more. |
| Suffix-safe wallet distance / BandReturnBound / 10897 certificates | SKIP: "n-13cc8947ee (Zabaione4): on no chain to an open step" | lit all "Collatz wallet distance cycle bound certificate"; notes "suffix-safe wallet BandReturnBound" | Internal notes only (n-da61a01e04, n-32819c60bd, n-92466bad57: computed distances m<=4000, doubling defect <=1 under one-gate proxy; no theorem). Literature: Simons 2005, Eliahou 1993, Bařina 2025 (cycle-length bounds; formal-conjectures `le_period_collatzShortcut`); Kiemes 2025 OSF. These are cycle-length lower bounds, a different object. | Unchanged. No external work bears on the suffix-safe distance; the project's own chain-membership reason stands. |
| prove-remaining-mergers, explore-gcd-period, older skip_parts | SKIP: "released many times / lowered by maintainers" | lit all on gcd period / merger vocabulary was not separately run (no standard-literature counterpart); fc and tc scans for Collatz | fc: only collatz_conjecture statements, Bařina 2^71 verification, cycle-length bound, no_nontrivial_cycles; tc: only Collatz-Wielandt (Perron-Frobenius, unrelated). No formalization of anything these parts needed. | Unchanged (administrative skip; not a literature question). |
| (OTHERS, passing) Per-height slices on walled rows; Profile214 / signed wallet | other teams' lines | notes "wallet" searches | n-bf86444ef6 (kelvinleung, 8:32) shows that team still landing on the three-gate gap. Nothing for us. | Leave alone. |

## Things I did not check
- No PDFs were read; none of the unrefereed items (Kramer 2607.10041, Bhuttoo SSRN, rStation 343/345/346, PA predecessor page) were verified, only titles and abstract lines.
- `./p feed search` returned HTTP 503; the notes search covered the project side.
- arXiv rate-limited (429) on 4 later queries; Bařina 2025 and Stérin were found via fc and exa instead.

## Lines most worth revisiting
None clearly. If the coordinator wants one low-cost look: (1) Clean ternary cylinder shares: skim Kramer arXiv:2607.10041 (2-adic/3-adic exponent-code constraints) for a technique, though the stated blocker (shares ~2^-190) is a magnitude, so a technique would need to change the count, not the proof. (2) New equivalences: rStation 343's affine-cover check (503,738 refinements) is the only item with a computational cover, comparable to our open_steps_iff files; it restates, it does not reduce. Neither changes the recommendation.

## Queries
| query | source | hits | kind |
|---|---|---|---|
| Collatz cylinder density 2-adic positive density coverage obstruction | all | ~30 (arxiv 3, zbmath 2, pa, oam...) | topic |
| 3x+1 residue class sieve obstruction Chinese remainder theorem | all | ~30 | topic |
| Collatz stopping time density Terras Everett almost all orbits | all | ~30 (Tao, Terras) | topic |
| Collatz Chinese remainder joint residue coverage obstruction | all | ~14 | topic |
| Collatz inverse tree ancestors predecessors forward cap bound open set | all | ~10 | topic |
| Collatz conjecture equivalent formulations equivalence | all | ~10 | claim |
| Collatz sufficient sets Monks Lagarias | all | 3 | topic |
| Collatz trajectory entropy histogram census statistics registry | all | 3 | topic |
| Collatz wallet distance cycle bound certificate | all | 5 | topic |
| Collatz ternary cylinder 3-adic positive share | all | 4 | topic |
| Bařina Collatz cycle length lower bound 2025; Stérin ancestors; Collatz open set positive density Tao | arxiv | 429 (no hits) | lead-from-results |
| Collatz | fc, tc, rst --problem collatz, pa | fc 8, tc 4, rst 6, pa 5 | topic |
| Collatz sufficient set (msc 11B83) | zbmath | 4 (Eliahou, Wirsching, Levy, Monks) | lead-from-results |
| collatz | oam | 0 | topic |
| CRT joint address coverage; suffix-safe wallet BandReturnBound; forward caps tied-row; ternary cylinder positive share; new equivalence of the conjecture | notes search | 3,3,0,3,3 | opposite/own vocabulary |
| wallet distance | feed search | 503 error | - |
