# Rosetta grades, 14 Dec 2026 (Sorbet53, Sonnet 5.5)

Edits are in docs/ROSETTA.md; each changed row carries "Graded by Sorbet53, 14 Dec" in its external-source cell.
A match means "known under another name", not that a project result is wrong. Searches: `./p lit all ... --slow --no-notes`.
Read in full: Petojevic-Tamura s11.1 (work/library/petojevic/text.txt), Applegate-Lagarias 2006 s2 (work/library/arxiv-math_0411140, added).
Abstract/review only: Garcia-Tal (zbMATH review), Endrullis (arXiv:1405.5662), Smarandache-Vazquez (Zenodo description), Pirinen (title), Ansari (abstract line).

## Contradiction (pair link / pair walk)
New? vs Cousin -> **Same**. Petojevic-Tamura arXiv:2611.39424 (UNREF) s11.1 Lemma 11.1: rho_n(x) = A_n x + B_n, A_n = 3^k, k = difference
of odd-step counts, state (k,B) a fair-coin Markov chain from (0,c), (0,0) absorbing. Ours: y = 3^k x + c. Only the normalisation of B differs.
So the survey's "automaton presentation not found" and the row's "New?" are both wrong.

## Per row (old -> new)
| row | old | new | query / source |
|---|---|---|---|
| pair link / pair walk | New? (contradiction) | Same | above; queries "Collatz pair of trajectories Markov chain coalescing offset 3^k x + c", "Petojevic Tamura coalescence Collatz" |
| relay pump | Special case + New? (pair state) | Special case; pair state Same; pump itself no match | follows from pair row |
| pair coalescence (unverified row) | Same / Cousin (automaton) | Same / Same | incidental: Lemma 11.1 |
| rank / price | New? (spec. price) | Cousin | Applegate-Lagarias 2006 s2 (see below); "ti:3x+1 semigroup" |
| Remaining P, open_steps_iff | Same; Remaining form New? | Same (equivalence); Remaining form New | "Collatz formalization Lean 4 reduces to no nontrivial cycle and no divergent trajectory"; formal-conjectures has the cycle half only |
| Source, Live, Guard... | New? / Internal | New (names) / Internal | "Collatz proof by well-founded induction sufficient set budget helper elements" |
| price / allowance / wallet | New? | New (names); structure Cousin (A-L price) | same query |
| Shield, Mark, owner | New? | New | "Collatz classes marked unmarked coloring sieve finite certificate" |
| door normal form | Special case + New? | Special case; 3-adic additions New | "Collatz 2-adic neighbourhood periodic point cylinder decomposition first deviation parity vector" |
| charge law chi | Cousin; chi New? | Cousin; chi New | "Collatz conserved quantity two trajectories merge invariant exponent difference" |
| world-transfer meta-theorem | Special case / New? | Special case; general form New; Cousin Smarandache-Vazquez | "3x+d generalization Collatz negative cycles ..." ; A-L s2 |
| never-closes certificate (B2) | Cousin; New? | Cousin (Endrullis-Zantema); multi-world form New | "Collatz-type map non-termination certificate regular language rewriting" |
| bounded gaps <=> Banach density 0 | New? | Cousin (Garcia-Tal 1999) | "Collatz Banach density ...", "Collatz syndetic set bounded gaps ..." ; stated equivalence not found |
| Lean method-barrier library | New? | New (genre Cousin: Pirinen) | "Collatz Lean barrier no finite cover obstruction" |
| phase-component never-closes | Cousin / New? | Cousin | as never-closes row |

Tally of the 14 "New?" rows by final grade: Same 2 (Remaining equivalence, pair link), Special case 3 (relay pump, door, world-transfer),
Cousin 5 (rank/price, chi row, never-closes B2, bounded gaps, phase-component), New 4 (Source/Live, wallet chain, Shield/Mark, Lean barrier library).
(The "New" ones are about names; "no match after search" is not "absent".)

## Applegate-Lagarias 2006 (J. Number Theory 117, 146-159; arXiv:math/0411140), s2
They induct on the size of m to show S contains every integer; a multiplier m in W = S^-1 goes "uphill" (costs size), moving a bad class mod 2^j
to a good class that decreases within j steps. -1 mod 2^j cannot be cleared by any finite list because iterates of -1 times multipliers stay negative.
Ours: a non-size well-founded weight with a budget price, helpers by joins, not semigroup closure. Verdict: **Cousin** (A-L = size-rank instance of
pay-then-descend). Prediction "stays Special case or Cousin, not Same" held. The -1 wall rows (never-t, finite fee, world transfer) keep their
existing A-L cites; the world-transfer row is Special case there (A-L is world -1, size rank).

## Format
Fixed: 11 rows with text after the last pipe (moved into the external-source cell), 6 rows padded with empty cells (97-102 old numbering),
and a header + separator added before the second table (it was split by prose). No content changed in format-only rows. All table rows now have 6 pipes.
Rows with "unverified" flags: untouched, except the pair coalescence row (incidental confirmation).

## Pass 2 (Sorbet54, 14 Dec): verify "unverified" rows of docs/ROSETTA.md
Rows tagged in the source column "Checked by Sorbet54, 14 Dec". Format: row | verdict | source | depth. Local library texts, Crossref, arXiv API, dagstuhl metadata.
- pair-link equivalences | Corrected (tags) | Monks 2006 Proc. AMS 134; Monks et al. = Discrete Math. 313 (2013) so REF; Andaloro 2000 mod 16 via Lagarias bib II | abstract/review
- rank / price | Verified | A-L s2; Yolcu-A-H s2-3 | full section
- helper | Corrected (tag) | Monks et al. Thm 4.1 read (back-tracing bound); REF | full section
- forest, leaf, depth | Verified partly | A-L Tables 1-2 prefix code mod 4096; Barina J. Supercomput. 77 | full section / metadata
- renormalization | Verified partly | B-L conjugacy (bib I 23); A-L Exp. Math. 4 is leaf counts, loose cousin; sub-progression claim not in sources | review
- WalletPersistentCut (Konig) | Verified | Endrullis-Zantema RTA 2015 = arXiv:1505.00478 | abstract
- never-t | Verified | A-L s2 "can never be eliminated" | full section
- growth constant 1.9318 | Verified; tag corrected | K-L s2.2: exceptional set O(2^0.94995k), 2^0.94995 = 1.9318; AMS 2010 chapter so REF | full section
- relay pump | Verified (pair state) | P-T Lemma 11.1; Lagarias 1990; Laarhoven-de Weger | full section / review
- pair link / pair walk | Verified | P-T Lemma 11.1(a)-(c) | full section
- 3-adic slope lemma | Corrected (tag) / Verified | Terras via K-L s2.1; Monks et al. REF | review
- finite fee table | Corrected | A-L only treat -1 and need infinitely many multipliers; the -17/-25 extension is NOT in A-L | full section
- worlds d | Verified partly | Sultanow abstract (3x+1 = 3x-1 local stats); A-L s2; Tao remark not found | abstract / full section
- leaf certificate at 2-adic points | Verified | A-L s2; "relativization barrier" is the survey's gloss | full section
- necessary condition N1 | Verified partly | Barina 2025 (2^71), Hercher (m<=91), Conway/Kurtz-Simon undecidability; "special to +1" is commentary; Tao slides, Rhin not found | abstract/review
- world-transfer meta-theorem | Verified partly | A-L s2; Smarandache-Vazquez Zenodo exists, title only | full section / title
- L1/L3/N1 closed forest | Verified | A-L s2 | full section
- WalletPersistentCut ~ Konig/regular | Verified | E-Z RTA 2015 abstract matches | abstract
- pair coalescence | Verified | P-T abstract, n^-1/2 bounds, Lemma 11.1 | abstract + section
- never-closes certificate | Corrected (id) | arXiv:1405.5662 is the WST 2014 workshop version; RTA 2015 REF paper is arXiv:1505.00478 | abstract
- price/rank induction | Verified | A-L s2; Yolcu-A-H (J. Autom. Reason. 67) | abstract + s2
- PartitionLeafBound | Not found | no source; textbook-trivial | none
- automatic predictor 21/25 | Verified (Cobham part); exponent Not found | Konieczny Acta Arith. 2023 (no Collatz/21/25 in text); Dhiman-Pandey abstract | full intro / abstract
- matrix rule removal | Verified | Yolcu-A-H Thm 3.8, Berstel (Thm 3.5); cell omits "others weakly" | full section
- ray-29 sufficiency | Verified | Monks 2006; Andaloro 2000 | abstract/review
- ray-29 first-failure | Verified partly | Lagarias 1985 survey; Siegel 2412.02902 abstract ("numen" not in abstract) | review
- generation lemma G1 | Corrected (partly) | Andaloro 2002 weak connectivity confirmed; Monks 2006 is sufficiency, not connectivity | review
- bounded gaps / Banach density | Verified partly | Garcia-Tal 1999 (bib I 69); equivalence not found | review
- Lean method-barrier library | Verified (genre cousin exists) | Pirinen Zenodo 24987706; Nashida Zenodo 23081491 (new genre cousin) | title
- coset invariant | Not found | two more searches (zbMATH, arXiv), only Belaga-type 3x+d bounds | abstracts
Counts (30 rows): Verified 21 (11 of these partly), Corrected 7 (tags/ids/-17 claim/G1 Monks), Not found 2. Not touched: rows 63-70 (prose), our-side text.
Unrefereed upgrades: Monks et al. 2012 and Kontorovich-Lagarias are REF (Discrete Math. 313; AMS 2010 book chapter).
