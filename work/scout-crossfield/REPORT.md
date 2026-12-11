# Cross-field scout (Gormless17, Fable 5.2, 2026-12-11) — local only, nothing posted

Status of everything below: exact-integer computation with independent replay. **Nothing is Lean-checked, no open
family is closed in Lean, and nothing here says how far the open steps are.**

## 1. What was built

One move, taken from planning / termination tooling (bidirectional search: grow the *backward* tree of a target
instead of a fixed forward menu), was added to two existing checkers. In both it produced new replayed coverage.

### 1a. Problem (b): 22 whole heights of the three rows at the unchanged cap 2^21 (`game_b.py`, `cert_b.py`)

Setting of n-89a5c4d46a (stopped affine forms, callback Q(c): P(c) <-> P(9c-1), prices `level(c)*c < 2^21*B`
with the levels of `ThreeSharedEndpointRank.W`). The old menu was "centre c0 -> 1 plus 2^A 3^E n" with E >= 0.
New menu: for a stopped terminal form X, **every form in the backward tree of X** (moves E: n -> 2n and
O: n -> (2n-1)/3, class-wide, depth <= 45) that is a k-uniform open Bottom parent, or is 9c'-1 for one. This is
the "second-order centre" move proposed as next step 2 of n-89a5c4d46a. The new helpers include E = -1
(slope 2^A*18, e.g. c = 2773836244 + 2^29*9k), which no centre menu contains.

Result (thresholds 224: 13, 303: 11, 314: 7, i.e. helpers must lie strictly below these heights, and are never in a paid class):

| row | heights closed (whole height, every cofactor k) | helpers | largest level*c/B (must be < 2,097,152) |
|---|---|---|---|
| 224 | 17, 16, 15, 14, 13 | 4, 5, 4, 4, 6 | 1,991,546 (h13) |
| 303 | 17, 16, 15, 14, 13, 12, 11 | 2, 2, 2, 1, 4, 3, 6 | 663,592 (h11) |
| 314 | 16, 15, 14, 13, 12, 11, 10, 9, 8, 7 | 1, 1, 3, 2, 3, 3, 4, 4, 4, 4 | 262,144 (h13) |

All helpers are in open low classes: 224 heights 3, 4, 5, 6, 8; 303 heights 4, 5, 6, 7, 9; 314 heights 1, 4.
Previous state (n-89a5c4d46a): remaining 224 h3-17, 303 h4-17, 314 h<=16, and "no chain for 303 h16, 314 h13-15,
224 h15-17" with the centre menu. **Remaining after this run (same search, K<=3 helpers per side): 224 h3-12,
303 h4-10, 314 h1-6.**

Examples (full chains in `run2/gb_*.out`):
- 303 h14, one helper: c = 873874 + 9437184k = 32B + 50 in 314 h1; T^20(c) = T^15(B), T^20(9c-1) = T^15(9B-1).
- 314 h16 and h15, one helper each in 224 h4 at ratio 96.
- 303 h17/16/15: two helpers, 224 h4 at ratio 2048 and 303 h5 at ratio 2304, same shape at each height.

Replay: `cert_b.py` reads only the printed chains and checks, for 100 cofactors per height (k < 40 and random k up
to 2^200): every orbit identity, connection of T^s(B) to T^s(9B-1), c = 1 mod 9, the helper's class and height
(recomputed), height below the thresholds, and the price. 7,200 helper instances, 0 failures. The identities are
affine in k with forced parities, so they hold for every k.

Not checked (same caveats as n-89a5c4d46a): (i) `level()` is the earlier worker's transcription of the W levels
and is the one imported input; (ii) that landed purchases keep their prices when the thresholds drop to 13/11/7
(the landed helper lists I know of use 224 h<=7, 303 h<=7, 314 h<=6, all still open); (iii) the Lean proofs.

Observation (computed, thresholds ignored): with at most 2 helpers the same search closes **every** height
14..40 of row 303 and 15..40 of row 314 (`fam_303.out`), from height 26 on with a single helper (e.g. 303 h38: one
helper in 303 h5 at ratio 64, level*c/B = 5184, against 9216*81 for the landed ladder). This points to a
one-helper family uniform in the height.

### 1b. Problem (a): link game G(v), backward odd moves double the helper coverage (`game2.py`, `verify2.py`, `compare.py`)

`work/four-bit/game.py` with one more move: before a call, a backward word of E/O moves (depth <= 8) instead of
doublings only. `base` mode reproduces the four-bit numbers exactly (17 helper classes, share 0.0085 at p = 12).

| depth p | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|
| helper share, four-bit baseline (K<=4) | 0.0085 | | 0.0164 | | 0.0262 |
| helper share, with backward words (K<=3, D=8) | 0.0364 | 0.0568 | 0.0773 | 0.0988 | 0.1203 |

At p = 16: 2716 minimal classes. Against the baseline run to depth 21 with K <= 4 (share 0.0578, open 0.3908):
**0.0817 of all v (20.9% of the baseline-open set) is new**. New share inside the branches v mod 32 =
1, 5, 9, 13, 17, 21, 25, 29: 0.333, 0.253, 0.250, 0.234, 0.088, 0.096, 0.266, 0.179. The share still grows by about
0.021 per level. Replay (`verify2.py`): 160,244 members, every identity and g < v, 0 failures. No branch mod 32 is
closed completely.

Typical new classes: 161 mod 2^10 (helpers 5+32t, 17+108t, 153+972t), 901 mod 2^10 (word EEOO, g = 676+768t).

### 1c. Rank levels in the link game (ranking-function synthesis): small gain

`rank` mode gives each closed helper class a level mu <= 1 (its worst helper ratio) and allows helpers with
mu(g)*g < mu(v)*v, so a helper may be larger than v. To p = 14: 613 classes against 602 (share 0.0782 against
0.0773); 7,984 replayed calls have g >= v, 0 rank violations. It is sound, and it is equivalent to inlining the
helper's own certificate, so it mostly saves search depth.

## 2. Shortlist of transferable techniques

| # | technique (source) | mapping | grade |
|---|---|---|---|
| 1 | Backward-tree / bidirectional search (planning, SAT certificate search) | (b) second-order centres; (a) backward words before a call | **substantive**: 22 heights (1a), +8.2% of v (1b) |
| 2 | Ranking-function synthesis, lexicographic and weighted ranks (Podelski-Rybalchenko 2004; Bradley-Manna-Sipma 2005) | (a) levels on closed link classes; (b) is already the shortest-path solution (n-1f08f51a16) | prototype works, small gain (1c) |
| 3 | Matrix / arctic interpretations for rewriting (Yolcu-Aaronson-Heule, arXiv 2105.14697; abstract read only) | (b) ranks that are max-plus linear in several features (height, cofactor digits) instead of level*size | plausible, untested |
| 4 | Size-change termination / disjunctive well-foundedness (Lee-Jones-Ben-Amram 2001; Podelski-Rybalchenko "Transition invariants") | (b) accept a certificate set when every cycle of the AND-OR helper graph has a strictly decreasing thread, without one global rank; would allow the 2-cycle (2;1,4) <-> rows only if some other measure decreases | plausible, untested |
| 5 | Coupling as an exact Markov chain | (a)/(c): for y = 3^j x + s the pair moves by a deterministic rule per bit of x: (x even, s even) -> (j, s/2); (even, odd) -> (j+1, (3s+1)/2); (odd, odd) -> (j-1, (s-3^(j-1))/2); (odd, even) -> (j, (3s+1-3^j)/2). The link rule starts at (1, 2), merging is (0, 0). A truncated transfer matrix gives rigorous lower bounds for the merge density and a place to add helper calls as extra transitions | derived here, untested |
| 6 | Transfer-matrix / automaton counting of 2-adic classes (CQCA arXiv 2007.06979, 4-state transducer arXiv 1907.00775; abstracts only) | exact share of E_G, LadderRes, and the C_2 start count as a weighted automaton instead of level-by-level enumeration | plausible, untested |
| 7 | Krasikov-Lagarias difference inequalities as a linear program (arXiv math/0205002) | (c) the inequality abs(Y_L) < #(S and C_2^coal and band L) of n-31bab0aa31 is the same kind of count; an LP over residues mod 3^k could give the constant | plausible, untested |
| 8 | Entropy compression / incompressibility | (c) a paid lower route as a short description of B; counts floor words | dead end for now: n-31bab0aa31 already has this count and the gap is the cylinder density, which compression does not see |
| 9 | Lyapunov / control-style potential on the (i, c, d) forms of n-52e730dfe8 | score L = i + c log2(3) is already the potential; best-first search is in place | dead end (already done) |

References 2, 4 and the coupling literature are cited from memory and were not re-read in this run.

## 3. Next steps

1. Lean and rank for 1a: the 22 link theorems (`affine_run` plus `decide`, 72 helpers) and the criterion at
   thresholds 13/11/7. Before delegating, check `level()` against `ThreeSharedEndpointRank.W` and re-check the
   landed purchases at the new thresholds.
2. Prove the one-helper family for 303 and 314 uniformly in the height (start from 303 h14: c = 32B + 50), and run
   `game_b.py` with K = 4-5 per side and a larger cap on 224 h<=12, 303 h<=10, 314 h<=6.
3. Link game: rerun `game2.py back` with D = 30 (the tree grows only about 1.17 per level) and K = 4 to depth 21, and
   feed the classes to the `LinkHelperClasses` checker (lean-dc7f4f72e549 family).

## 4. Files

`game_b.py` (search, rows), `cert_b.py` (independent replay), `run2/gb_{224,303,314}.out` (the 22 chains),
`run1/` (same without thresholds below the caller), `fam_303.out`; `game2.py` (link game, modes base/back/rank),
`verify2.py`, `compare.py`, `res_back_P16_K3_D8.json`, `prog_*.txt`.
Reproduce: `python3 -I game_b.py 303 17 11 45 3 2097152 150 13,11,7` (seconds);
`python3 -I cert_b.py 13,11,7 run2/gb_*.out`; `python3 -I game2.py back 16 3 8` (8 minutes).
