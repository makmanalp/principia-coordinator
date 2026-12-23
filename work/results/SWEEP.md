# Baseline redo sweep of RESULTS.md (backlog #525), Sorbet325, 2026-12-23

Rows: `sweep-baseline-2026-12-23.tsv`. 42 entries (1.1-1.19, 2.1-2.7, 3.1-3.3, 4.1-4.5, and the 8 unnumbered Lean entries as 5.1-5.8).
Per entry: `./p prior` (statement), one `./p lit all --no-notes`, three `gh search code` queries on md, one each on tex and lean.
Judged mostly from titles, abstracts and fragments; only the hits marked read or quoted were opened. Repos holding only PDFs are invisible to code search (unchecked). A missing hit is not evidence of novelty.

## Counts (best verdict per entry)

- SAME: 7 entries (7 rows)
- EARLIER-ELSEWHERE: 7 entries (8 rows)
- RELATED: 12 entries (17 rows)
- NOISE: 16 entries (16 rows)

## New finds (not credited in RESULTS.md; coordinator to apply)

- 1.11: Shupe, 18 Oct 2026, odd amplitude > 3, https://doi.org/10.5281/zenodo.23487349 . Stronger than our entry (and earlier than 15-17 Dec Sturmian-packing credit). Abstract only; unreviewed. Candidate for an erratum on n-1aeb0e7e01.
- 3.3: rStation collatz_227, 25 Nov 2026, sparse tripling implications, https://rstation.ai/papers/collatz_227 . Stronger than our equivalence. Candidate erratum on n-80b95ab8ed.
- 2.3: El Jaouhari, Lean repo of 14 Oct 2026, https://github.com/neljaouh/uniform-syracuse-atoms-lean . inf m_k > 0 is claimed; RESULTS says not settled. We already knew (n-4d4a3a8801, with uimspeedrun n-80477cea9b): an index omission, not a discovery.
- 1.3: eliottcassidy2000/math THM-4716, 19 Oct 2026 (balanced words), additional earlier source next to Knight.
- Worth a 'related' line: Douzi 2026 (1.1, divergent orbits), Ouroboros 9 Dec (1.3, Sturmian words), Mira-Cult 22 Nov (4.3, map modifications).

## SAME / EARLIER-ELSEWHERE rows

- 1.1 SAME: RESULTS credit (Pusalkar collatz-effort) https://github.com/samarthpusalkar/collatz-effort (2026-12-09) : already credited; NOT retrieved by any of this sweep's queries (recall miss); not re-read
- 1.3 EARLIER-ELSEWHERE: github eliottcassidy2000/math THM-4716 https://github.com/eliottcassidy2000/math/blob/main/01-canon/theorems/THM-4716-balanced-collatz-cycles-are-three-smooth-ladders-and-are-free.md (2026-10-19) : NEW, balanced-word part only: balanced word is an integer 3x+d cycle iff (2^q-3^p) divides d; Knight is already credited for that case
- 1.5 EARLIER-ELSEWHERE: corpus Vaidman 2026 https://doi.org/10.5281/zenodo.23823197 (2026-10-30) : already credited: two-block base cases; general reducible theorem is anton's n-2c042a003c
- 1.8 EARLIER-ELSEWHERE: corpus Vaidman 2026 https://doi.org/10.5281/zenodo.23823197 (2026-10-30) : already credited: same 2x2 minor
- 1.8 EARLIER-ELSEWHERE: note n-d2d3d75bd8 (jackrichardson) n-d2d3d75bd8 (2026-12-22) : already credited: cocycle
- 1.10 EARLIER-ELSEWHERE: corpus Simons-de Weger 2005 https://doi.org/10.4064/aa117-1-3 (2005) : already credited
- 1.11 EARLIER-ELSEWHERE: exa/zenodo (Shupe) https://doi.org/10.5281/zenodo.23487349 (2026-10-18) : NEW, stronger: every nontrivial cycle has odd max/min > 3 (Lean claimed, unreviewed; abstract read); our band forces ratio about 2 (6.18 version 2.06)
- 1.13 SAME: corpus Lagarias 1990 https://doi.org/10.4064/aa-56-1-33-53 (1990) : already credited for (i); source not re-read
- 1.16 SAME: Halbeisen-Hungerbuehler 1997 quoting Eliahou Thm 2 https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf (1993) : already credited: every cycle with minimum m has |C|/#odd <= log2(3+1/m), i.e. 2^S <= (3+1/m)^K
- 1.17 SAME: corpus Boehm-Sontacchi 1978 corpus:W7248939990 (1978) : already credited (cycle equation)
- 2.1 SAME: lit all (Petojevic-Tamura / Leen) see RESULTS 2.1 (2026) : already credited as known; not re-read
- 2.2 SAME: corpus Leen, Exact rates in Collatz synchronization https://doi.org/10.5281/zenodo (corpus W72...) (2026) : already credited: order n^-1/2; not re-read
- 2.3 EARLIER-ELSEWHERE: github neljaouh/uniform-syracuse-atoms-lean (El Jaouhari) https://github.com/neljaouh/uniform-syracuse-atoms-lean (2026-10-14) : Uniform Syracuse atom bound c*3^-n: settles inf m_k > 0, which entry 2.3 calls unsettled. Already in our n-4d4a3a8801, missing from RESULTS.md
- 3.3 EARLIER-ELSEWHERE: rst collatz_227 https://rstation.ai/papers/collatz_227 (2026-11-25) : NEW, stronger: conjecture iff R(q)=>R(3q) for q in a sparse decidable set S of odd q (abstract read); ours (all odd u) follows; AI-written
- 5.5 SAME: corpus Terras 1976 corpus:W2151214850 (1976) : already credited

## The two from-memory citations

- 1.16 Eliahou 1993: **confirmed** through a secondary source (Halbeisen-Hungerbuehler 1997, section 4.2, Theorem 2): for every cycle with minimum m, |C|/#odd <= log2(3+1/m). That is the entry's inequality at a cycle minimum. Eliahou's paper itself not opened.
- 1.16 Crandall 1978: **related, not verbatim**. Same source (Lemma 8) quotes Crandall as m < n(3+1/m)^(n-1)/(2^l - 3^n), built on the same product. Crandall not opened. Neither covers the prefix (divergent-minimum) form. Suggested wording: 'as in Eliahou 1993 (Theorem 2 as quoted by Halbeisen-Hungerbuehler); cf. Crandall 1978'.
- 1.18 Browkin-Brzezinski 'exponent 2n-5': **correct as a conjecture** (zbl 0804.11006, Math. Comp. 1994, abstract): examples force exponent >= 2n-5, and they conjecture 2n-5+eps suffices. Say 'conjecture'.

## Recall on known answers (baseline for the splitting work)

Searched this sweep's raw prior / lit / gh outputs for the source RESULTS.md already credits:

- Missed by all three: Pusalkar collatz-effort (1.1, 1.2, 1.3, 1.4, 1.5, 1.11); Vaidman for 1.5 (found for 1.8); absolutelies (1.13); Applegate-Lagarias (4.1); Valbuena note/paper (2.3); joshuaalsalihi n-faa22b4d42 for 1.11 (my free-text prior; the per-note run did find it).
- Found: Knight, Dubickas, Lagarias 1990, Simons-de Weger, Leen (2.2), Eliahou/Crandall, Boehm-Sontacchi, Monks, Terras, Belaga.
- Pusalkar Thm 24.1(a) -> note is the intended known-answer test row; at baseline it is missing.

## Per-entry runtime (sum of call seconds, includes rate-limit waits inside calls; the three streams ran in parallel)

1.1 52s, 1.2 67s, 1.3 108s, 1.4 84s, 1.5 76s, 1.6 114s, 1.7 106s, 1.8 77s, 1.9 62s, 1.10 87s, 1.11 84s, 1.12 64s, 1.13 61s, 1.14 102s, 1.15 87s, 1.16 252s, 1.17 62s, 1.18 85s, 1.19 271s, 2.1 51s, 2.2 60s, 2.3 94s, 2.4 65s, 2.5 116s, 2.6 136s, 2.7 128s, 3.1 71s, 3.2 78s, 3.3 102s, 4.1 58s, 4.2 63s, 4.3 107s, 4.4 65s, 4.5 110s, 5.1 98s, 5.2 126s, 5.3 80s, 5.4 67s, 5.5 306s, 5.6 62s, 5.7 64s, 5.8 125s

Total call time 4133 s; wall time about 75 min, mostly GitHub code-search limits (the first gh query of 1.16 and of 1.19 failed to parse on punctuation and returned nothing).
