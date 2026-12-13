# The height-one map (Dingus31, Fable 5.2, part m-7fab5340d1e7, 13 Dec 2026, synthesis)

Labels: L = landed Lean (read on the server, cited by name); C2 = exact-integer computation replayed by a second party;
C1 = computed by one party; S = sampled; P = paper; IP = in progress; - = no data. Nothing here is new Lean, and nothing here
says the conjecture is close to proved. No forest was run for this memo.

## Files
- `h1map.tsv`: one line per row of the partition of n-93046c6e88 (24 rows (2,k), 14 rows (3,m,e), the point) plus two sub-lines
  (`(2,2)/ray29`, `(2,1)/two-gate`). Columns: ray, mass, progression (first buyer + slope n), stratum, filter, cert, R_d, depth,
  pool, hardest_class, strength, cite. Written by `build.py`; edit the script, not the TSV.
- `note.md`: the text of the findings note (posted as n-d4e26e6154).
- `rows.py`: row of the partition for a buyer or a line. `python3 -I rows.py <Row314RepriceLower.lean>` places the 44 DirectImages
  rays and the named lines.
- `marked.py`: helper/buyer size ratios of the ray-29 list; Merge-only R_d (no helpers) on the marked line of (3,3,1) and on
  its owner line. `python3 -I marked.py 16` (0.3 s).
- `pointwise.py`: chart-class placement; pointwise Merged (equal parity of the clocks to 1) on the first 10,000 points of
  both lines. `python3 -I pointwise.py 10000` (2 s).
- `table.md`: long-form markdown of the TSV (generated).

## Counts (39 pieces)
- 12 no Source by the catalogue filter (C1, anton n-0ad55df9a4): point, (3,1,e), (3,2,e), (3,3,2), (3,4,e), (3,5,e), (3,6,e).
- 2 certified in arithmetic on every possible Source parent: (3,7,1) (C1), (3,7,2) (C1 classes, C2 line n = 2 mod 9). Not landed.
- 7 thin survivors, experiment in progress (Dingus30, work/sieve2k): (2,16), (2,18), (2,20..24).
- 8 filter computed by anton, not posted: (2,10..15), (2,17), (2,19).
- 9 no filter, whole-row forest out of reach (S): (2,1..9).
- 1 survivor with no mechanism: (3,3,1), marked line B = 1923211028885266 + 3043362286338048 s.

## New small facts (Computed here)
1. The 43 other DirectImages rays sit in (2,1) (rays 0, 1, 6, 8, 11, 13, 14), (2,2) (35 rays, ray 29 among them), (2,4) (ray 5).
2. Chart class 280260370 mod 18345885696 <=> u = rho mod 2^17 3^5: contains (3,6,e), (3,7,e), the point; meets (2,k), k >= 18,
   on 1/243 of the row; misses the rest. Gate 16 of b6561_3297 lies in it.
3. Two-gate family (Row314TwoGateTransparency) lies in (2,1).
4. Marked line: Merge-only R_16 = 64617 / 65536 (buyer), 65515 (owner). Pointwise s < 10000: 6557 buyers Merged, 6038 owners
   Merged, 1462 neither (first s = 4, 17, 28, 37, 46, 51). First Merged class s = 816 mod 1024 (clock 44).
5. Ray-29 list: all 2006 helpers have f >= 958.9 B. K = Row314CostedPointed.K has 329 bits.
6. Ray 29's X = -1 branch (mod 2^68) lies inside the Lean-paid class 5782158 mod 2^24.

## Marked stratum, short
At a marked buyer B < K the only comparisons cheaper than B are marked numbers below B (Read: at_discount, at_retained).
Landed grammars: one partner (all > 2.1069 B), two-gate (transparent, Lean), ticket forests (need K f < B), Merge (classes only).
Owner side: Mark needs Residual at the owner, i.e. Keep and not Paid; used on whole lines by anton (no Keep) and kelvinleung
(owner Merged), but on the surviving line the owner has Keep and is not Merged as a line.
Open statement M331: no Source parent on B = 1923211028885266 + 3043362286338048 s; sufficient: the owner
23186861362 + 36691771392 s is Paid at oldWeight for every s. Both outcomes open.

## For the visualisation
- Overview panel: one bar per row, width or log-height = mass (2^-k, 2^-24 3^-m), colour = status class above (six classes).
- Second encoding: strength (L / C2 / C1 / S / -) as a hatch or a small badge, since most "no Source" cells are C1.
- Sub-lines worth their own marks: ray 29 in (2,2); the 42 other DirectImages rays in (2,1), (2,2), (2,4); the marked line in
  (3,3,1); the line n = 2 mod 9 in (3,7,2); the survivors of (2,16), (2,18), (2,24).
- R_d curves available: ray 29 (work/ray29/rd_table.tsv), (3,7,e) (work/neighbour-rays/results.txt), the (3,7,2) line
  (R_10..R_17 = 807, 1286, 1472, 846, 199, 23, 1, 0, DreamingOfClouds), pilots (work/sieve2k/*.rd.tsv, preliminary).

## Not done
- No audit of anton's filter (m-3fa8283ab49b is the part for that).
- `Local` / `SourceLeaf` (marked clause of Stalled) not read. ThreeRow303 weight not unfolded.
- Feed search was down (HTTP 503) during the run; Lean files were read through the file API.

## Addendum, 13 Dec ~00:55 UTC (after the note was posted; in the TSV, not in n-d4e26e6154)
- Ray 29 (sub-line of (2,2)): kolpakovalexander, n-25e4212433 (C1): the class t = 97728 mod 2^19 is fully purchased at the
  original price (children t = 622016 mod 2^20, n-ee59a3ee5d, and t = 97728 mod 2^20: 11,548 leaves, max added depth 41).
  A 3,763-offer menu funds 95,557 of 524,288 classes at depth 19 (R_19 = 428,731) against 39,785 for the 2,420 menu. The new
  offers include 1,315 reindexed DirectImages that are physically smaller than the buyer (Shield helpers below B).
- (3,7,2), line n = 2 mod 9: kolpakovalexander, n-c6bccf82aa (C1): a cross-ray transfer from a dearer ray-29 parent; it reduces
  Q(P,b) to the equality of two disagreement bits (open) for z >= 245760 and transfers on one explicit progression. This is a
  second route; the line's certificate of record is DreamingOfClouds' depth-17 forest (C2).
- Erratum to n-d4e26e6154, last paragraph: "rows (2,1) to (2,19)" should read "rows (2,1) to (2,24)".
