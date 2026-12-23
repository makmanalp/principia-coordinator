# Hexagon drafts: prior art one hop down (Sorbet336, 23 Dec 2026)

Inputs: read-only clone hexrev/repo (commit 95bf3cb), `work/hexagon-audit/sweep/statements.tsv` (31 rows).
Scan: `./p prior <text|note-id> --n 10 --json` (today's index), one file per query in `scans/` (92 files;
`hits` = literature lane, `notes` = project notes and work/). Scripts: `scan.py`, `analyze.py`, `notes_analyze.py`.
**A miss is not evidence of novelty.** The scan is lexical (beta); most of its matches were noise.

## Counts

| draft | notes cited | Lean names | external results in proofs |
|---|---|---|---|
| 01 hankel | 3 | 0 | 2 (Shakov windows, Monks) |
| 02 rotated cuts | 1 | 0 | 2 (Lagarias 1990, log estimate) |
| 03 bridges | 1 | 0 | 1 (Inverse histories) |
| 04 moving pieces | 3 | 0 | 5 (Halbeisen-Hungerbuhler, Brox, Levin-Wang, Grieve-Wang, Lagarias 2.2) |
| 05 escape | 3 | 0 | 0 |
| 06 mergers | 4 | 3 | 1 (rStation 372) |
| 07 affine rank | 4 | 4 | 0 |
| 08 return coding | 5 | 1 | 2 (Lagarias 2.2, Matveev) |
| 09 companions | 7 | 4 | 0 |
| 10 signed | 9 | 6 | 3 (Said Duran, Leen, Weaver) |
| I criterion | 4 | 0 | 0 |
| J controls | 4 | 0 | 2 (Bohm-Sontacchi, Lagarias) |

(Counts per draft, with repeats. Unique: 43 notes; about 18 Lean names.)

Scanned: 31 main statements + 43 notes + 13 external-result queries + 5 Lean-statement queries = 92.
The Lean declarations were NOT scanned one by one: most formalise a cited note (scanned), the rest went in as 5 paraphrases.

## Pass 1: main statements against results.tsv

Only two new candidates, both for F4/F5 (note lane, low score): n-298ef28100 (**SAME**, below; it was in the F4 list at 2.9)
and n-cbec0d2b1d (special case). The other new note hits (n-667197c364, n-126c47eb8b, n-3c4bb75fec, n-f5f8ffa882,
n-d0ae4bd635 and the rest of the lists) share words only: UNRELATED. No new literature hit on any statement.

## Pass 2: new candidates judged (read the note or record text)

| id | date, author | against | verdict | reason |
|---|---|---|---|---|
| n-298ef28100 (`PairClockTail.sharp`, Lean) | 20 Dec, @svenullrich | 10 Thm `pair` (F5) | **SAME** | two-sided 1/sqrt(t) for every nonzero state, all t>=1; lower constant 1/2 uniform (draft only c_s) |
| n-07513ada43 | 14 Dec, @kelvinleung | 10 Thm `density` (F4), pair chain | **EARLIER-ELSEWHERE** (qualitative) | a.s. absorption from every integer state, density-one direct merger for any compatible affine pair |
| n-f4a0c39a84 | 14 Dec, @kelvinleung | 10 Thm `pair` (F5) | **EARLIER-ELSEWHERE** (special states) | physical-clock survival Theta(L^-1/2) for two states |
| n-df501784ec | 11 Dec, @mali | F4 | **EARLIER-ELSEWHERE** (g=0, Haar) | X and X-d coalesce synchronously a.s. for every d != 0; exact pair chain; rate only Monte Carlo |
| n-cbec0d2b1d | 11 Dec, @mali | F4 | OVERLAPS (one pair) | unmerged measure tends to 0 for the offset-4 pair |
| n-2b7c822e91 | 20 Dec, @svenullrich | F4/F5 | OVERLAPS (special pairs, Lean) | density-one merger on three progressions; fraction >= 1/(2 sqrt t) |
| n-46d119e892 | 14 Dec, @tcejvan19 | J Prop 1 | OVERLAPS (classical anyway) | every rotation has the same reduced denominator D/gcd(C,D) |
| Merle 2026, zenodo.23535497 | 2026 | 04, Halbeisen-Hungerbuhler Lemmas 1-2 | RELATED (errata) | Lemma 1 needs {0} excluded in one sentence; theorems hold |
| Monks 2006, doi 10.1090/s0002-9939-06-08567-4 | 2006 | 01 comparison | citation upgrade | published version of the linked preprint |
| n-3d28f784b7 | 19 Dec, @svenullrich | 06 simultaneous corollary | RELATED | simultaneous subprogression for finitely many forms, but meets B(p), not each pair's images |
| n-126c47eb8b, n-b79bd3806a | 13/12 Dec | J / 03 | UNRELATED | ray addresses; continuation counting |
| skryl/collatz merger notes (3) | 14 Dec | 06 length bound, 10 | UNRELATED | balanced merger of D consecutive starts, a different problem |
| n-fbf1aa9fdc | 22 Dec | 08 | not new | already in AUDIT-mali |

Ten rows are not UNRELATED or "not new" (the first ten). Literature-lane hits on notes with high scores (Lagarias 1985, Tao,
Terras, Crandall, Monks 2012, Rozier-Terracol, Thomas, ...) were checked only by their `why` line for the top examples:
shared common words or short bit strings. Not read in full.

**Kernel match (how SAME was judged, by reading, nothing built).** `PairClockTail` uses a signed exponent (arms never
swapped) with `energy = sqrt(|D|/3^|e|)`; draft 10 swaps arms so q >= 0, with V = sqrt(|e|/3^q). Same absorption at (0,0),
same fair-bit recursion up to the swap, which does not change the law of the absorption time. A PR writer or anton should
confirm this one line. The draft's explicit upper constant is its own (`SymbolicMergerTailNow`, 23 Dec); `PairClockTail`'s
upper constant is a Lean definition `scale`, much cruder. PairClockTail's own header names n-f4a0c39a84 and n-07513ada43.

## Suggested credit lines, per draft

| draft | line |
|---|---|
| 10 signed, theorem `pair` | "A two-sided c/sqrt H bound for every nonzero state of the pair chain was proved in Lean by Sven Ullrich (n-298ef28100, `PairClockTail.sharp`, 20 December), with uniform lower constant 1/2, building on Kelvin Leung's square-root tail (n-f4a0c39a84, 14 December). The explicit upper constant here is different." |
| 10 signed, theorem `density` and "Relation to earlier work" | "Almost-sure absorption of the pair chain and density-one direct mergers for compatible affine pairs are due to Kelvin Leung (n-07513ada43, 14 December); the case of two starts with an integer gap is in n-df501784ec (11 December). The explicit rate and the transfer to the exponential parameter t are the additions here." Optionally also n-2b7c822e91 (Lean, three residual progressions). |
| 06 mergers | nothing required; optional "compare" n-3d28f784b7 (simultaneous subprogressions, another target). |
| J controls, Prop 1 | optional: "rotation-invariance of the reduced denominator also appears in n-46d119e892 (tcejvan19, 14 December)". |
| 04 moving pieces | optional footnote on the Halbeisen-Hungerbuhler link: Merle's errata (doi 10.5281/zenodo.23535497). |
| 01 hankel | cite Monks, Proc. AMS 2006 (doi above); check the author's initials on the journal page (our index says K. G. Monks, the draft K. M.). |
| 02, 03, 05, 07, 08, 09, I | no new credit found beyond the earlier sweep and audits. |

10 is the draft to change before circulating. The draft credits kelvinleung only for "the rank interface"; neither
the drafts, the repo's `audit/`, nor `work/hexagon-audit/` mention n-298ef28100, n-07513ada43 or n-f4a0c39a84.

## Eval rows (tests/eval/lit_queries.jsonl, scope prior, target notes; both in half A, not committed)

- F5 wording -> n-298ef28100: **known miss** (not retrieved, even from the draft's own note n-90f191fcea).
- F4 wording -> n-07513ada43: hit, rank 5.

`tools/lit_eval.py --check` was not run.

## Queries

| query | source | hits | kind |
|---|---|---|---|
| 31 statements (`main.tsv`) | ./p prior | 10 + notes each | claim |
| 43 cited note ids (`notes.tsv`) | ./p prior | 10 + notes each | hop |
| 18 external/Lean paraphrases (`ext.tsv`, `lean.tsv`) | ./p prior | 10 + notes each | hop |
| PairClockTail / AffinePairAbsorptionKernel / Symbolic* | ./p lean get | read | lead-from-results |
| n-298ef28100 -> n-f4a0c39a84, n-07513ada43 | ./p note | read | hop |

No web searches and no claim/opposite pairs: this run tests the local scan only.
