# Which project tables are worth completing (#170)

Dingus69 (Fable 5.2), strategist, 14 Dec 2026. Reference case: the cheap-tests matrix (`work/matrix/EVAL.md`).
Labels: **Measured** = counted from the file named; **Computed** = exact integers, my two scripts here (about 1 s in
all); **Paper** = my argument, unreviewed; **Reading** = judgement. Nothing here is Lean-checked. Completing a table
about approaches is not progress on Collatz itself; each row below says which kind of progress it is. Nothing here
says how far the conjecture is from proved.

## Summary

| # | table | size | filled | cost to finish | value | verdict | rank |
|---|---|---|---|---|---|---|---|
| 6 | worlds × cycle structure | 10 worlds × 5 core columns (106 cycles) | was ~40% (registry: 7 cycle lists, one partial); **100% now** for starts ≤ 20,000 | done here; 3 census cells left, ~$0.5 | better controls, explains matrix column L | **complete fully** (core done) | 1 |
| 8 | last-line chain states (Δ, g) | box Δ 0..4 × g −8..8 = 85 cells; 78,722 states to depth 24 | 8 named; named states carry 24.6% of open time | 5 states, $3–5 reasoning; full table is infinite | explanation; the one table about an open link | **selective** (5 states with g < 0) | 2 |
| 3 | Rosetta grades | 76 rows × 4 columns | 28 rows clean (37%); 14 "New?", 30 "unverified", 1 contradiction, 18 malformed | selective $4–6; full $8–10 | outreach, credit, one steer | **selective** (New? rows, the contradiction, format) | 3 |
| 2 | barriers × methods | 21 barriers × 13 approaches = 273 | ~20 cells stated (7%); 6 of 8 survey barriers are matrix rows already | 2 derived columns $2–3; full $12–15 | steering, consistency check on the matrix | **selective** (2 derived columns, 3 cells) | 4 |
| 5 | (2,k) rays × status | 24 binary rows × 7 = 168 (41 rows × 7 = 287 with ternary) | binary 91 of 168 (54%); 0 rows finished, 7 in progress, 17 untouched | selective $3–5; full = CPU-days, others' data | rule-outs inside one grammar; world-blind | **selective** (never-t column, 2 Mark cells) | 5 |
| 7 | equivalence catalogue | 1,055 rows (list); grid G3 mod 64 = 64 cells | list complete as a lower bound; grid ~13 of 64 decided | 1 cell $4–8 (Lean); grid $200+ | legibility; every cell is a restatement | **leave**; 1 cell on demand | 6 |
| 4 | KG directions × fields | 70 × 8 = 560 | 210 nonzero (37.5%); 74 of 90 in the big block | $0 as is; $15–25 to turn counts into states | a map, not a table | **leave as is** | 7 |
| 1 | tracker grid | 3 ranks × 121 tiles = 363 | 359 funded (98.9%); the 4 others are one cell | not a table task | scoreboard | **leave** (Principia's) | 8 |

Reference: the matrix cost $10.83 for 221 cells (brief $3.77, runner $0.87, evaluator $6.19), about $0.10 per predicted
cell, and returned 13 misses, 5 of them facts, one new control (row 21) and 7 page edits: roughly $2 per fact.
A table pays like that when (a) cells have a small set of states, (b) a rule predicts them beforehand, (c) most
cells are cheap runs. Tables 6 and 8 have all three; 2, 3, 5 have them on a subset; 1, 4, 7 have none.

## 6. Worlds × cycle structure (rank 1, completed here)

- **Where.** `principia/controls/registry.py` (cycle lists for 7 of 10 worlds; none for 233, 269, −139; w13 lists 6 of
  the 10 I find), CONTROLS rows 15, 17, 18, 19, 21, EVAL §4.1(a). No single table existed.
- **Now.** `work/periodic-tables/worlds_cycles.tsv` (Computed, 0.15 s): every cycle reached from a positive start
  ≤ 20,000 in the ten registry worlds, with length l, odd steps q, q/l, unit or not, basin share, and a class:
  **B** balanced (q/l = 1/2), **U** above the floor of row 21 (q/l > 0.609090), **M** anything else.

| world | unit cycles | q/l present | classes |
|---|---|---|---|
| 3x+1 | 1 | 1/2 | B |
| 3x−1 | 3 | 1/1, 2/3, 7/11 | U U U |
| 3x+5 | 5 | 1/3, 3/5, 17/27 | 3 M, 2 U |
| 3x+7 | 1 | 2/4 | B |
| 3x+13 | 9 | 1/4, 5/8, 15/24 | 1 M, 8 U |
| 3x+31 | 1 | 12/23 | M |
| 3x+37 | 3 | 3/6 | B B B |
| 3x+233 | 19 | 48/107, 8/13, 16/26 | 1 M, 18 U |
| 3x+269 | 18 | 5/9 and multiples | 18 M |
| 3x−139 | 36 | 7/11 and multiples, 74/136 | 35 U, 1 M (a negative cycle) |

- **What the pattern says.** (Paper, one line; the inequality is the standard cycle equation, the reading is ours.) On a positive cycle of 3x+d the product of (3 + d/x) over the odd
  points is 2^l. So d < 0 forces q/l > log 2/log 3 = 0.6309, and every positive cycle of a negative world is U; d > 0
  forces q/l < 0.6309, and U is the window (0.6091, 0.6309), which is the cycles whose odd points average above about
  8.3 d (geometric mean of 3 + d/x below 2^1.6418 = 3.1207). A hypothetical nontrivial Collatz cycle is the extreme
  member of that class. This derives column L of the matrix for every world with no run: sees where a U exists,
  silent otherwise. It agrees with EVAL §4.1(a) on all ten worlds.
- **Scan** (`worlds_scan.py`, Computed, 1 s; 334 worlds, |d| ≤ 499, starts ≤ max(2000, 30|d|); a cycle whose basin
  misses that range is not seen). For d > 0 (167 worlds): all unit cycles balanced in 24; some U cycle in 16; neither
  in 127. Worlds with exactly one unit cycle: 46 with d > 0, of which 8 balanced (d = 1, 7, 65, 107, 185, 205, 427,
  451) and 38 of class M (19, 31, 41, 43, ...). **No world in range has a unique unit cycle of class U.**
- **Cells that change something.** (1) EVAL found only two positive controls for transport objects (3x+7, 3x+31);
  the scan offers 45 beyond Collatz, so "holds in a world with one unit cycle" can be replicated instead of resting
  on two. (2) The empty cell "unique unit cycle, class U" would be the sharpest control for word-density bounds: a
  world that looks like Collatz in count and trips the floor. It is empty to |d| ≤ 499; U cycles come with company.
  (3) The column "divergent orbit known" is empty for every 3x+d world (row 5 of CONTROLS says so already); that is a
  famous open column, not ours to fill.
- **Left:** entrances at the unit cycles 19, 23, 29 of 3x+37 (EVAL §5 item 3; three `entry` runs, ~$0.3); registry
  cycle lists for w13, w233, w269, w−139 (tooling, mechanical).
- **Risk.** None of reproducing barriers; it is the control side. Not world-blind by construction.
- **Kind of progress:** rule-outs (sharper controls) and explanation. No statement about 3x+1 beyond its own row.

## 8. Last-line chain states (rank 2)

- **Where.** n-d9af3d2599 and n-e5b08b0da2 (Dingus66), `work/last-line/relchain.py`. Arms satisfy v = 3^Δ u + g; six
  states are named: Pair (0,1), odd source (1,2), even source (2,−1), After (2,2), Far (3,−5), merged (0,0).
- **Measured** (`chain_states.py`, Computed, exact, 0.2 s; reproduces the merged share 0.415235 at depth 24).
  78,722 states are visited by depth 24. In the box Δ 0..4 × g −8..8 (85 cells) 64 are visited and 21 never; 20 of
  those 21 are the columns g ≡ 0 mod 3 at Δ ≥ 1 (Paper: there v ≡ g mod 3 and v has taken an odd step, so 3 ∤ v).
  Named states carry 24.6% of the time-summed open mass. Heaviest states: (1,2) 10.3%, **(1,−1) 8.0%**, (2,−1) 5.4%,
  (1,1) 5.1% (the only gate to merged), **(1,−2) 4.4%**, (0,−1) 4.2% (Pair with roles swapped), **(1,−4) 3.6%**,
  (3,−1) 2.7%, (2,2) 2.7%. Grid: `chain_states.txt`.
- **What an empty cell would say.** The note's own next step 2 asks for "a rule on the states with g < 0, where
  almost all open mass sits". The table names them. Cells: is there a free relation at (1,−1), (1,−2), (1,−4), that
  is, a transfer of the pair {u, 3u + g} to a smaller on-line index, as there is at Pair? Each candidate has a
  built-in test: it must fail in 3x+5, where (0,0) is unreachable (n-d9af3d2599 §7).
- **Bookkeeping cells:** masses of deeper states; names for states below 1%.
- **Cost.** $3–5 reasoning (Fable) for the three bold states plus (3,−1); replays are seconds. Lean only if a rule
  is found ($4, delegated).
- **Risk.** Dingus66's obstruction (item 5, paper) excludes every finite tree of the named grammar, so a finite
  list of state rules cannot close the line; the table can only organise where a non-finite argument must act.
  A crude regex of `catalogue.tsv` for these shapes found 3 rows mentioning 3x−1 and none for 3x−2, 3x−4, 9x−5; that
  is a pointer, not a fill.
- **Kind of progress:** explanation, and a precise target list for one open link. As hard as the whole line in the limit.

## 3. Rosetta grades (rank 3)

- **Where.** `docs/ROSETTA.md`, 76 rows (35 under Barriers) × (external equivalent, grade, our source, their source).
- **Measured.** 28 rows are clean (graded, both sides sourced, no flag). 14 carry "New?" (6 of them outright), 30
  carry "unverified" or "not verified" (mostly from the AI comparison survey), 15 have only unrefereed external
  sources, 15 have an empty external-source cell, 1 has a flagged contradiction, 18 do not have five columns.
- **Cells that change something.** (1) "rank / price: New? vs Applegate–Lagarias multiplier induction": if the grade
  is Special case, their "−1 can never be eliminated" is our barrier family A with a 2006 citation, which changes how
  the barriers note is presented outside. (2) "pair state: New? vs Cousin (contradiction flagged)": the newer row
  for the relation chain (Said Duran) probably settles it; one of the two rows is stale. (3) "bounded gaps ⇔ Banach
  density 0: New?": a self-contained statement; if it is new it is the easiest thing here to show an outsider.
- **Bookkeeping:** the 18 malformed rows, the Konieczny exponent, the Krasikov–Lagarias attribution.
- **Cost.** Lit worker (Sonnet) ~$0.15 per row for source checks: 30 flags ≈ $4–5. Fable for the three cells above
  ≈ $2. No Lean. Other people's input helps on (1): ask in chat whoever has read Applegate–Lagarias 2006.
- **Risk.** No mathematics at stake; the risk is the opposite one, calling something new that is not.
- **Kind of progress:** outreach and credit; cell (1) is a steer.

## 2. Barriers × methods (rank 4)

- **Where.** n-5b1335d716 §4 (13 barriers A1–A5, B1–B5, C1–C3 with "rules out" and "escape routes": complete as a
  list); n-c7c5d8d2a5 (8 survey barriers); n-3ce80b163c (the chain against survey barriers 1, 2, 5); n-9c9b09ec7f
  (four barriers against Gates D). No grid exists.
- **Measured against the matrix's 13 approaches:** 21 × 13 = 273 cells, about 20 stated (13 + 4 + 3). Six survey
  barriers are matrix rows under another name: 1 ↔ r9, 2 ↔ r1 and r16, 3 ↔ CONTROLS row 8 and column E, 4 ↔ r5,
  5 ↔ r6 and r7, 6 ↔ r3. Barriers 7 (matrix interpretations) and 8 (checker soundness) have no row. The internal
  barriers speak about prices and finite certificates, so only columns A, F, J, K, M can meet them: 65 real cells.
- **Cross-link that fills cells for free (Reading).** Family A is "uniform over all invariant predicates". An
  approach that is blind on r1 (world transfer) goes through for a label other than ReachesOne, so it sits under
  family A; one that sees r1 does not. That gives a derived column for all 13 approaches from the matrix.
- **Cells that change something.** K × B1 and K × C2: does the fee tower's growing price leave the finite fee table
  and the bounded additive window, as its notes say? J × B2: is Dingus66's no-finite-tree obstruction the landed
  `LagRuleAndFiniteCoverObstruction` in other coordinates? If yes it can cite Lean; if no it is a fourteenth barrier.
- **Cost.** Two derived columns (under A? under B?) and the three cells: $2–3 reasoning, no runs. Full grid $12–15.
- **Risk.** By construction it restates the barriers. Worth it only as a consistency check: a cell where the
  matrix says "sees r1" and the barriers note says "P-uniform" would be a real contradiction to chase.
- **Kind of progress:** steering.

## 5. (2,k) rays × status (rank 5)

- **Where.** `work/h1map/h1map.tsv` (n-93046c6e88 partition, map n-d4e26e6154), `work/sieve2k*`, sweep n-483d49729c.
- **Measured.** 41 rows × 7 status columns. Binary rows (2,1)..(2,24): 168 cells, 77 empty; 17 rows have no
  certificate attempt ("out of reach by sampling, 1e9–1e23 leaves"), 7 are in progress, none is finished. Ternary:
  11 of 14 "not needed (no Source)", 2 certified, 1 none. Sweep: (2,18) and (2,16) blocked for the same-owner grammar
  by explicit never-t; (2,20)..(2,23) with DreamingOfClouds.
- **What empty cells would say.** R_d and depth cells say whether one pool closes one ray. They are world-blind
  (forests transfer to 3x+5, CONTROLS row 1) and the PRIMER's standing fact applies: a certificate for finitely many
  classes of one piece does not close it. Filling them is the replay drift the user asked us to avoid.
- **Cells that change something.** (1) Mark on the never-t of nodes 2143 and 2526 (t = 6, 19, 27, ... and 7, 8, 12,
  ...; sweep next step 1): if Mark fails on all of them, the same-owner forest on Marked t is back in play; if it
  holds on one, the block stands at the level of integers. (2) A new column "never-t for the stated pool: first t",
  by the clock test (seconds per row once terminals exist): one integer per row replaces a forest run as the first
  question.
- **Cost.** (1) $2–3 (the Mark predicate in exact integers from the Lean definitions). (2) ~$1 mechanical for rows
  with posted terminals (k = 16, 18, 20–24); rows 17, 19 and 1–15 need forms from @anton. Full R_d: CPU-days.
- **Kind of progress:** rule-outs inside one grammar; saves compute. Says nothing about whether those buyers are Sources.

## 7. Equivalence catalogue (rank 6)

- **Where.** `work/equiv-catalogue/` (n-0d64d9786b): 1,055 rows, 653 files, 9 shape groups. A list, and by its own
  warning a lower bound (about 4,800 feed files seen only through the feed).
- **The grid inside it** (G3): which residue classes r mod M of adjacency indices suffice. Mod 64, from the landed
  list as quoted there (Reading, not recomputed): at least 0 mod 64 sufficient, 12 classes vacuous (inside 4 mod 8 or
  2 mod 16), 32 mod 64 the named target, about 50 undecided.
- **What a cell would say.** By G1 (paper, in the catalogue) no class can be shown insufficient without refuting
  Collatz, so each cell is "certificate found" or "none up to size S". Every row is a sufficient hypothesis as hard
  as the conjecture, and all are forced-step identities, hence world-blind: the two-factor rule predicts the whole
  shape × control grid as blind, so running it would teach nothing.
- **Cost.** One cell = certificate search plus a landing, $4–8. The grid: $200 and up.
- **Verdict.** Leave. Land `collatz_iff_crest_17_mod_32` only when an audit needs the citation. A mechanical
  cross-walk catalogue group A ↔ chain state (Δ, g) ↔ index m (~$1.5) would give table 8 its "landed link" column.
- **Kind of progress:** legibility.

## 4. KG directions × fields (rank 7)

- **Where.** `work/kg/data.json` (Pandoro71): 70 clusters × 8 fields, counts of notes by keyword vote.
- **Measured.** 210 of 560 cells nonzero, 105 with three or more notes. Among the 15 clusters with ≥ 20 nodes and
  the 6 mathematical fields, 74 of 90 are nonzero. The README calls the field votes heuristic and noisy.
- **What an empty cell says.** "No note here used these keywords": neither "untried" nor "tried and failed". The
  informative gaps are missing columns: the survey's three underexplored fields (×2×3 rigidity, Mahler Z-numbers,
  function-field analogues) are not among the eight.
- **Cost.** Making cells into states (landed / blocked by a named barrier / untried) is the dossier and LINES work
  again: $15–25, mostly rereading. Adding three keyword columns: ~$1.
- **Verdict.** Leave as a map. **Kind of progress:** legibility only.

## 1. Tracker grid (rank 8)

- **Where.** `./p tracker grid` (Principia's board). **Measured:** three ranks × rows 224, 303, 314 × heights: 363
  tiles, 359 funded, 3 partial, 1 open. The four unfunded tiles are one cell, row 314 at height one, seen at three
  ranks. Side table: sparse example, 23 of 64 rows witnessed (part m-dbcf7430cac6, held by @jackrichardson).
- **What the empty cell says.** By `open_steps_iff` it is the remaining content of the conjecture in this chain.
  It is not a cell one completes by running a table; table 5 is its decomposition into 40 pieces.
- **Verdict.** Leave. Ours to read, not to fill.

## Cross-table links, and whether to build an atlas

| link | what it gives |
|---|---|
| table 6 class (B / M / U) → matrix column L | L × world for any 3x+d world, no run |
| table 6 unique-cycle worlds → matrix rows r1, r17 | 45 more positive controls for transport columns |
| survey barriers 1–6 ↔ matrix rows r9, r1/r16, row 8, r5, r6/r7, r3 | 6 of 8 barrier rows inherit matrix cells |
| matrix row r1 state → barrier family A | "blind on r1" = under family A, for all 13 approaches |
| catalogue group A (88 pair links) ↔ chain states (Δ, g) ↔ adjacency index m | one coordinate system for tables 7 and 8 |
| tracker tile 314-1 ↔ h1map's 40 pieces ↔ barrier B5 | where the open tile lives and which grammar is blocked on (2,18) |
| Rosetta "Barriers" rows ↔ barriers note ↔ CONTROLS | outside names for rows of tables 2 and 6 |

**Atlas: no merged table.** The cell types differ (verdict states, counts, list entries, Lean tiles) and a merged
page would hide that. What is worth having is the join keys in one small file: control row number, world d, barrier
id (A1..C3, survey 1..8), approach letter, chain state, note id. About $2–3 of tooling, and only after two more
tables use `matrix.json`'s cell format.

## The cheapest cells with the most expected information (all tables)

Each has a prediction written before any run, as in the matrix brief, so a miss is readable.

| # | cell | run plan | cost | prediction |
|---|---|---|---|---|
| 1 | table 6 / matrix I × r17: entrances at the unit cycles 19, 23, 29 of 3x+37 | three `./p controls` entry censuses, Sonnet | $0.3 | two populated entrances at each (sees), 75% |
| 2 | table 8: free relation at (1,−1), (1,−2), (1,−4)? | Fable; derive candidates from the four step rules, replay on integers, test in 3x+5 first | $3–4 | none at bounded clocks beyond those passing through (0,−1) or (2,−1), 70% |
| 3 | table 5: Mark on the never-t of nodes 2143, 2526 | Opus or Fable; Mark from the Lean definitions in exact integers, at t = 6, 19, 27 and 7, 8, 12 | $2–3 | Mark holds on at least one never-t of each node (block stands), 65% |
| 4 | table 2: columns "under family A" and "under family B" for the 13 approaches, plus J × B2 | Fable, paper, from matrix.json and n-5b1335d716 | $2–3 | A, B, J, K, M under A; C, I and L's integrality face outside; no contradiction, 85% |
| 5 | table 3: the rank / price row against Applegate–Lagarias, and the pair-state contradiction | lit worker for the 2006 paper, Fable for the grade | $2 | grade stays Special case or Cousin, not Same, 70% |

The matrix's own cheapest cell (E × r7 to 2^24, EVAL §5 item 1, minutes of C) still ranks with item 1.
Total for the five: about $10–12, the price of the matrix.

Files: `work/periodic-tables/ASSESSMENT.md`, `NOTE_DRAFT.md`, `worlds_probe.py`, `worlds_cycles.tsv`, `worlds_scan.py`,
`worlds_scan.txt`, `chain_states.py`, `chain_states.txt`.
