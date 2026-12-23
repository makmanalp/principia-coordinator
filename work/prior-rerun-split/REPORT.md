# Did the #523 statement split find more prior art? (Sorbet331, 23 Dec)

**No.** No new SAME, OVERLAPS or EARLIER-ELSEWHERE hit on any statement tested.

## Method
- `ab.py`: A/B on today's index (rebuilt 15:05). Same queries with the child table (`cfts`) hidden (off) and visible (on,
  CHILD_W 0.8). This isolates the split from other index changes. Pandoro374 did not save raw top lists, so a
  before/after against its run was not possible.
- Statements: 31 Hexagon rows (q1-q3 via `lit local`, the original scope, plus `prior` on the statement) and 34 numbered
  RESULTS.md entries 1.1-4.5 (`lit local` on statement and title, plus `prior`). The 8 unnumbered Lean entries were skipped.
- "New" = a work in the on top 10 of some query for the statement that is in no off top 10 for it. Our own work/
  files, mali notes and the public results repo are removed from `lit local`. Raw lists: `ab.json`, `new.json`.

## Counts
| set | statements | new works | of which child (`#`) | SAME | OVERLAPS | EARLIER |
|---|---|---|---|---|---|---|
| Hexagon sweep | 31 | 8 | 8 | 0 | 0 | 0 |
| RESULTS.md | 34 | 6 | 6 | 0 | 0 | 0 |

- All 14 new works came through `lit local` (9 note children, 5 oam children). `prior` added none: it does not search
  notes or work/ files, so only oam children can reach it.
- Children held 61 of 2197 top-10 slots (2.8%). Three more were new children under a work already seen.
- 15 works fell out of a top 10 to make room, two of them corpus papers (Schuster for G1, Choi 2016 for J3). None is
  cited in our sweeps or RESULTS.md (checked by id).
- Non-UNRELATED table: empty. All 14 judged UNRELATED. No eval row added.

## Noise examples (the failure mode)
1. `oam:...Strongly-polynomial-linear-programming...#Corollary-3` (J3, rank 9): fixed points of rational circuits, matched
   on "fixed point / one point / counterexample".
2. `oam:...Rational-homology-and-Quillens-conjecture...#Proposition-3` (E3, rank 7): group theory, matched on
   "minimal counterexample".
3. `oam:...Hilberts-tenth-problem-over-the-rational-numbers...#Lemma-5` (I1, rank 7): number-field valuations.
4. `notes:n-56ab7df36f#Claim-u0` (1.12, rank 2): a row-224 donor branch, against an elementary slope-gap inequality.
5. `notes:n-d816556128#Lemma-4` (1.18, rank 3): the nearest miss. No vanishing subsum in an HV18 unit equation, the same
   Evertse tool on a different tuple; it is not the lap-tuple control.

Two patterns: a short statement-only row wins on generic words ("counterexample", "fixed point", "independent"), and
a child is titled only "Theorem u0" / "Lemma u1", so the hit list gives no clue without opening the parent.

## Known answers
| case | off rank | on rank |
|---|---|---|
| Yates Thm 1 wording -> n-71a7a8fc23 (eval L231) | 7 | 7 |
| same -> n-bb22a2d193 | 15 (14 with own filter) | 15 (14) |
| Pusalkar 24.1(a) wording -> n-d0ae4bd635 (eval L232) | not in top 100 | not in top 100 |

For L232 Pusalkar's own doc is rank 1 in both. No movement from the split on either case.

## Limits
This measures prior-art yield on 65 statements we had mostly already swept; it says nothing about queries that quote a
theorem buried in a long document, which is what the split was built for. All judgements are mine, one reader.
