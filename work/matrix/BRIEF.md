# Cheap-tests matrix: completion brief (#168)

Dingus67 (Fable 5.2), strategist, 14 Dec 2026. Plan only: **no cell was run for this brief** (only the `collatz`
baseline, to time the harness: pair, chain and density each finish in 0.6 to 2 s). Every lowercase cell below is a
prediction (Hoped), logged before any run. Uppercase cells are already on the page or stated in a cited note
(Computed or Paper there; nothing in the matrix is Lean-checked except the Shield chart and the landed chain
themselves). The matrix says which controls an approach can or cannot pass; it says nothing about how far the
conjecture is from proved.

## 1. Rows (17: 16 from CONTROLS.md + 1 proposed)

Keys keep the CONTROLS.md numbers, so nothing in the docs is renumbered.

| key | control | harness ids | change |
|---|---|---|---|
| r1 | World transfer 3x+d | w5,w13,w233,w269,w-139 | kept; w-1 lives in r16, w7/w31/w37 in r17 |
| r2 | (1/5)Z lattice refinement | w5 `--mode scaled` | kept; for identity/chain/pair columns it is r1's w5 cell (derived, no run) |
| r3 | Rational-cycle integrality | `controls cycle WORD --d D` | kept |
| r4 | Planted multiples of 3 | planted3,planted3pow | **absorbs row 11** (same setting; the page repeats one sentence in both rows) |
| r5 | 5x+1 | 5x+1 | kept |
| r6 | Matthews-type map | matthews | kept |
| r7 | Ouroboros map | ouroboros | kept |
| r9 | 2-adic point -1, thread points | manual | kept |
| r10 | Positive-offset geometry | manual | kept |
| r12 | Offset d in world d (literal offsets) | w5,w7,w13,w-1 `--mode literal` | kept; this is the *literal* reading, r1/r2 the *scaled* one |
| r13 | Wrong-target label "visits 5" | visits5 | kept |
| r14 | Periodic invariant label 5 \| n in 3x+5 | mod5-w5 | kept |
| r16 | Reflection x -> -x (3x-1) | w-1 | kept |
| r17 | Balanced worlds 3x+7, 3x+37; 3x+31 | w7,w37,w31 | **absorbs row 15** (same worlds; 15 = sign test, 17 = rate test, both one cell of column H) |
| r18 | 3x+5 persistent minimum 347 | w5 `--label entrance:347` | **new on the page** |
| r19 | Planted persistent minima: T(5):=10; 3x-1 m=17, 5; 3x+5 m=23 | row:19 | **new on the page** |
| r20* | 3-adic ball around -1 (all-residue word density) | manual | **proposed** (n-20576686e0 section 2); needs a CONTROLS.md row from the coordinator |

Retired as a row: **row 8 (Tao / GGM themselves)**. It is a theorem, not a setting where a conclusion is false; its
row is n.a. in every cell and its content is column E. Keep it in CONTROLS.md as a citation rule.

## 2. Columns (13)

| key | approach | claims | input object (harness kind) |
|---|---|---|---|
| A | Forest closure | a finite 2-adic forest of affine helper identities closes a ray | k=18 forest, 817 helper identities (identity) |
| B | g identity (thread) | one identity covers the thread point as a form, moving the rung | one affine identity on the -1 thread (identity) |
| C | E8 north test | a cap on the word list is empty iff no extra cycle | word -> (P, d) list; own code e8wc.py (dedicated) |
| D | E8 south test | band weight tends to 0 iff no escape | same list, band weights (dedicated) |
| E | Density theorems: Tao/GGM + Lau | almost all orbits get small; every prescribed target has positive predecessor density | literature; Lau part as `reach >= c x` (density) |
| F | Landed coverage chain (planted-map audit) | the Lean chain's coverage steps hold for T | Lean files (manual) |
| G | Angular energy (anton, kolpakov) | A(X) <= X^p with p < 12/7 (or 1.9333) forces arrival; half-variance law n-e1db65aa4c | E8 heat sum of a label; threshold proxy: thin-set count `<= x**(2p-3)` (density) + scripts |
| H | Merger and sign estimates | pair x, x+u merges except O(1/sqrt t) (Leen's U; n-e1db65aa4c 12-14); single-bit sign S_n | offset pairs (pair) ; sbit.c |
| I | Two branches (n-a3364890cb) | B_j = o(4^j) or M_j = o(2^j) on unbounded scales gives both open steps (with Lau + Inselmann) | entrance populations U, V into a persistent minimum m (dedicated census on label entrance:m) |
| J | Last line: relation chain + pair leaves (n-d9af3d2599) | Pair_a(n): P(1+3^a n) <-> P(2+3^a n); merged / on-line pair / open shares per depth | `{"a": 6}` + lastline.c leaves (pair) |
| K | Fee tower / helper chains (n-165bb9f4c9) | (S_k): a failed B has a failed call below F_k B; F_k/2^k -> 0 would give Q on 82 mod 576 | four Sheet call tables (chain) |
| L | H_wdens (ryansandford n-20576686e0) | word count F_D(s,z) <= C D^A (1+z)^beta(alpha) at integer z, 3 not dividing z; then min(U,V) = o(N) when Z_j(m) >= j^B | counts N(s,D,z) of inverse-gap words mod 3^D (dedicated DP, paper) |
| M | Depth-uniform Shield chart (n-cba029a4ff, Lean) | Shield(B t) lies on 7 through + 16 wide affine pairs at every depth >= 7; no payment claimed | 23 affine pairs from the Lean lists (identity) |

Old column 7 is split into G and H: rows 11, 13, 14 test the energy bound, rows 12, 15, 17 test mergers and signs.

## 3. The grid, with predictions

Codes. Uppercase = known, keep: **S** sees, **B** blind, **X** breaks, **N** n.a. Lowercase = my prediction
(s, b, x, n) with how to get it: **a** = `./p controls` automatic, **d** = dedicated script, **m** = manual
(paper or Lean reading by the evaluator), **=** = derived from another cell, no run. `B+ab` = known for some ids,
extend automatically to the rest.

| row | A | B | C | D | E | F | G | H | I | J | K | L | M |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| r1 worlds | B+ab | B+ab | S | N | B+ab | N | B | ab | ds | ab | B+ab | mb | ab |
| r2 (1/5)Z | =b | =b | S | mn | =b | N | =b | ab | mb | =b | =b | mb | =b |
| r3 integrality | N | N | S | N | N | N | N | N | N | N | N | N | N |
| r4 planted 3 | B | ab | mn | N | B | S | B | as | ms | ab | ab | mn | ab |
| r5 5x+1 | B | mb | ds | S | S+as | N | ab | as | ms | ab | mb | mb | N |
| r6 Matthews | S | mn | mn | mn | N | N | mn | as | N | ab | N | N | N |
| r7 Ouroboros | B | mb | ds | mn | B | N | mb | ab | N | ab | N | N | N |
| r9 -1 thread | X | B | N | N | N | N | mn | mb | mn | X | N | N | mn |
| r10 offset geometry | N | N | B | mn | N | N | mb | N | N | N | N | N | N |
| r12 literal offset | N | N | N | N | N | N | N | X | mx | S+as | N | N | N |
| r13 visits 5 | ab | ab | N | N | ab | ms | B | =b | S | ab | B | B | ab |
| r14 mod 5 in 3x+5 | ab | ab | N | N | ab | N | B | =x | ds | S | an | =b | ab |
| r16 reflection | B | B | S | N | B | N | B | B | S | ab | ab | =b | ab |
| r17 balanced | ab | ab | S+ds | N | B | N | B | B | ds | ab | ab | =b | ab |
| r18 min 347 | =b | =b | ds | N | ab | N | mb | =x | S | N | =b | =b | =b |
| r19 planted minima | ab | ab | mb | N | ab | ms | mb | ab | S | ab | B | =b | ab |
| r20* 3-adic -1 | N | N | N | N | N | N | N | N | mn | N | N | X | N |

### 3a. Exact commands (automatic cells)

Baseline first: each input with `collatz` must print `holds`. Then one call fills a whole column:
`./p controls matrix --kind K --input FILE [--meta ...] --name <col> --json > work/matrix/out/<col>.json`
(all 21 registry ids), plus the per-row variants below. Defaults `--samples 2000` (identity: 200), pair `--depth 16`.

| col | command tail |
|---|---|
| A | `--kind identity --input work/matrix/in/forest_k18.tsv` |
| B | `--kind identity --input work/matrix/in/g_thread.tsv` |
| M | `--kind identity --input work/matrix/in/shield_chart.tsv` |
| K | `--kind chain --input work/fee-halving/calls_stage1.tsv --meta clock=7,modulus=1152,initial=82,bound_bits=54`; stage 2 `clock=8,modulus=2304,initial=1810,bound_bits=68`; stage 3 `clock=9,modulus=4608,initial=658,bound_bits=87`; stage 4 `clock=10,modulus=9216,initial=2962,bound_bits=84` |
| J | `--kind pair --input work/matrix/in/pair_a6.json --depth 16` (and `pair_a0.json`) |
| H | `--kind pair --input work/matrix/in/merge_u1.json --depth 16` (and u = 2, 3, 5) |
| E | `--kind density --input work/matrix/in/lau_reach.json --samples 12` |
| G (r5 only) | `./p controls run 5x+1 --kind density --input work/matrix/in/ang_thresh.json --samples 12` |

Row variants: r1 and r2 for pair kinds add `--mode scaled` (`./p controls run w5,w13,w233,w269,w-139,w7,w31,w37
--kind pair --input … --mode scaled`); r12 is `./p controls run w5,w7,w13,w-1 --kind pair --input … --mode literal`;
r18 is `./p controls run w5 --label entrance:347 …`; r13 on the planted map is `plant5`, on the label `visits5`.

### 3b. Reading harness verdicts into cells (needs judgement; the runner records raw verdict + witness)

- `blind` -> blind. `sees` -> sees.
- `breaks` -> **sees** when the `collatz` baseline holds and the failing step is one the approach uses there
  (example: merge share 0 for literal offsets in 3x+5); **breaks** when the approach's own stated claim covered the
  setting, or the baseline fails too.
- `breaks` in *literal* mode for identity/chain inputs on 3x+d worlds, and on r5/r6/r7 for any identity/chain
  input, is uninformative (3x+1 identities are just false for another map). The cell needs the object rebuilt
  under that map; until then it stays "not run" with the prediction below. Those cells are marked m, not a.
- `holds` is not a matrix state. If the control's failure set misses the candidate's domain (planted3 against
  callers prime to 3) the cell is blind; if the statement is true for that label (K x r14) it is n.a.
- Pair kind (H, J): also compare `merge_share_k16` with the baseline for the same input; a drop of more than a
  third counts as sees even when the harness prints `blind`.
- Density kind: keep the `table`; fit the log-log slope of the count. Slope near 1 = blind; below 0.9 against a
  linear bound = sees.

### 3c. Reasons (one line per rule; the rules are the calibration test)

Row rules.
1. **Scaled worlds (r1, r2, r16, r17, r18) are invisible to transport columns** A, B, J, K, M and to the word
   count L: affine identities and the word -> residue map move along x -> dx. Prediction b in all of them.
2. **Literal offsets (r12, r14) are seen exactly by columns that use fusion of offset 1**: H (known), J (merged = 0,
   known for w5; predicted s for w7 and w13, b for w-1 where every offset is a unit multiple of d = 1), and the
   fusion input of I part B (predicted x in 3x+5, by the same unit-mod-d argument).
3. **Label swaps and thin plants (r13, r19 plant5, r4 planted3pow) are invisible to every map-level object**:
   A, B, H, J, K, M predicted b (no arm of a large caller meets 5 or a power of 3 before its clock; the fee tower
   already shows 0 of 86,748 arms through 5). Only base data sees them: F predicted s (the plant contradicts the
   verified range at n = 5).
4. **Drift change (r5)**: seen by anything that uses 3 < 4: D (known), Lau in E (known; harness confirms the
   N^0.65 slope), H predicted s (offsets grow by 5/4 per step on average, merge share saturates below the baseline),
   I predicted s (Lau and Inselmann inputs fail; the counts U, V are o(N) so the *target* is true there, which is
   the informative part). Not seen by G (a reach set of size N^0.65 is below the visibility floor X^(2p-3) =
   X^0.867) or J (pairs still merge and still disagree).
5. **Cycle worlds are seen by integrality-type objects**: C (known; predicted s for w37, w31, 347, 5x+1 cycles 13
   and 17, Ouroboros) and I (predicted s at every cycle minimum with two entrances prime to 3: w7 m=7 with
   entrances 595, 2387; w5 m=5 with 425, 1705; w13, w37 by the same scaling of Collatz's entrances 85, 341 into 1).
6. **Points of measure zero (r9)**: X for finite trees (A, J known), n or b for everything statistical.

Column rules.
- L (H_wdens) is predicted **blind in every row where it applies**: it is a statement about words, the same in every
  3x+d world, and its consequence excludes bounded-Z roots, which is where r13, r18, r19 live. r20* is the one
  place its unweighted parent breaks (known).
- M (Shield chart) and B: blind wherever they apply; they are charts and rung moves, with no payment claimed.
- K: blind in every world; r14 predicted `holds` (for P = [5 | n] the scaled arm 9v - 5 keeps the residue, so Q is
  true and the control has no teeth): **an**.
- I: the only new column predicted to see most cycle rows, because its target is a count that is false exactly
  where an extra cycle has two populated entrances. r4: predicted s only at the step "the odd part after an odd
  step is prime to 3" (the Laws.odd place); the count itself is 0 there, i.e. blind.

Single cells that need a sentence. H x r4: s on planted3 (a third of all starts never merge), b on planted3pow.
E x r1: b, but in many-cycle worlds (w233, w269, w-139) the basin of 1 may be thin, so report the fraction, not only
the verdict. G x r6, D x r6, C x r6: n (the E8 set-up assumes multipliers prime to the base). M x r9 and K x r9: n
(limit points 82 and 7570 are natural numbers). C x r19: b (the planted cycle {5, 10} is not a parity word, so the
word list cannot represent it). I x r9: n (the size cap m^512 <= N excludes m near -1 mod 2^(5j)).

### 3d. Manual cells: what to check

- F x r13, F x r19: which landed lemma first uses n = 5 (verified range) once T(5) := 10 or P = visits 5.
- I x r4, I x r5: read n-a3364890cb's reduction under the plant / under 5x+1 and name the first failing step.
- I x r2, L x r1/r2/r5: write the covariance z -> z/d of R(h) in two lines; for 5x+1 the DP mod 5^D is optional.
- I x r12: is the offset-fusion input of part B the same statement as Leen's U (then x in 3x+5 by n-69d3a2c010)?
- G x r7/r10/r18/r19, H x r9, D x r2/r7/r10, C x r4, B x r5/r6/r7, K x r5: one paragraph each from the cited notes;
  say "not decidable from the notes" where that is the truth instead of forcing a state.

## 4. Inputs to construct (work/matrix/in/)

| file | content | source |
|---|---|---|
| pair_a6.json, pair_a0.json | `{"a": 6}`, `{"a": 0}`; literal replay variant adds `"leaves_file": "work/last-line/out/leaves_a6_line_k16_all.txt"` (collatz and r12 only) | work/last-line/ |
| merge_u{1,2,3,5}.json | `{"class": [0, 1], "arms": [[1, 0], [1, u]]}` | n-4a703cfe73, work/critic-anton-bounds/scripts (b1_pairs.c, b6_pairmc5.py) |
| lau_reach.json | `{"quantity": "reach", "bound": ">=", "f": "0.01*x", "odd": true}` | n-856c14c67c |
| ang_thresh.json | `{"quantity": "reach", "bound": "<=", "f": "x**0.867"}` (2p - 3 at p = 1.9333) | n-b85df88e51, n-51a0e924b9 |
| forest_k18.tsv | identity rows `xc xs i yc ys j` for the 817 used helpers: caller B(t) = 12795861003431698 + 23110532361879552 t against helper X + Y t; clocks i, j found by forced-orbit search (`principia.affine` maps.forced_orbit), then checked with `collatz` (symbolic = rows) | work/critic-barriers/k18c-used/used.tsv, work/world-control/ |
| g_thread.tsv | the g identity as one identity row | work/gate-minus1/verify_g.py, worlds_g.py |
| shield_chart.tsv | the 7 `through` + 16 `wide` pairs (f0 + f1 u against g0 + g1 u), clocks by the same search | work/lean-5f1f09ad5f10/Row314DepthUniformShield.lean |
| twobranch_census.py (dedicated) | for a world and m: count odd n < 2^j (j = 14..20) by entrance e = last odd value before first arrival at m, using `principia.controls.worlds` (make_world, label entrance:m); print the two largest populations and their ratio to 2^j | n-e98a7ae973, n-016d6fa415 (check against 283,426 / 12,095 / 30,717 at m = 347) |
| wdens_dp.py (dedicated, optional) | N(s, D, z) for D <= 12 and max_z F_D; confirm the -1 ball enhancement 7.14 / 9.59 / 12.18 at s = 2D | n-20576686e0 sections 1-2 |
| e8 north reruns | e8wc.py on w37, w31 and the 347 cycle of 3x+5 | work/e8-worldcontrol/ |

## 5. Order and cost

1. **Seconds, inputs exist**: baselines; J (`matrix` on pair_a6, then scaled and literal variants); K (four stages).
   15 cells from about 10 commands.
2. **Minutes**: H (four merge files), E (lau_reach), G x r5.
3. **Construction, then seconds**: forest_k18.tsv, g_thread.tsv, shield_chart.tsv (columns A, B, M: 18 cells).
   The clock search is the only real work; a wrong file shows at the `collatz` baseline.
4. **Dedicated**: twobranch_census.py on (w5, 347) as a check, then (w5, 5), (w7, 7), (w37, 37), (w13, its cycle
   minima), planted3, 5x+1 (m = 13, 17). E8 north on w37, w31, 347.
5. **Manual** (evaluator): section 3d.

Above ~10 CPU-minutes, or new code beyond a short script (defer unless the evaluator asks): C x r5 and C x r7 (E8
north rebuilt for another multiplier; r7 is backlog #146), K x r5 (tower rebuilt under 5x+1), L x r5 (DP mod 5^D),
the census at j > 22 in pure Python, density runs in the many-cycle worlds beyond `--samples 12`.

Estimate: one Sonnet runner for steps 1-4, about $4-6 and under 15 CPU-minutes; a second only if the E8 reruns are
wanted ($2-3); Fable evaluator about $4-5 for the 31 manual cells plus the gap reading.

## 6. Gap questions for the evaluator

1. **Does the table have rank two?** My predictions come from row type (scaled world / literal offset / label or
   thin plant / drift change / cycle / measure-zero point) times column type (transport: A, B, J, K, M; word count:
   L; statistical estimate: E, G, H; integrality or count: C, I; base data: F). Score the automatic cells against
   section 3 and list every miss; a miss is a new fact about that approach.
2. **Columns blind in every applicable row** (predicted: B, K, L, M): no control decides them. For each, name the
   residual statement that carries all T-specific content (K: F_k/2^k -> 0; L: bounded-Z roots, case (b); M:
   payments on the through rows; J: reaching state (0,0)). Is that residual itself testable by a control?
3. **Rows nobody sees** (predicted: r4 with planted3pow outside F; r9 outside finite trees; r13 outside F and
   I). These mark where a proof must use base data. Does any new column break the pattern?
4. **Is column I faithful?** It is predicted to see every cycle row. Is there a world with an extra cycle whose
   minimum has fewer than two populated entrances (so that B_j = o(4^j) is true there)? That would be a control for
   the reduction itself.
5. **Predictions whose failure would change the picture most**:
   - J x r16 = b. If the 3x-1 merge share differs from Collatz's, fusion is not reflection-symmetric and row 19's
     note ("fusion cannot be the separating input") needs revisiting.
   - I x r17, I x r14 = s. If a balanced world's cycle minimum lacks two positive entrance populations, the
     two-branch target does not detect that cycle.
   - H x r5 = s. If 5x+1 pairs merge at the Collatz rate, the merger estimate does not use negative drift, and
     column H joins the drift-blind columns.
   - A, M x r19 = b. A forest or chart arm through 5 before its clock would make that object 5-aware.
   - K x r14 = holds. Failed buyers there would mean the scaled arm is not what section 3c assumes.
6. **Least sure** (judgement, not structure): J x r6 and H x r6 (the harness may return n.a. for a mod-3 map),
   E x r1 in many-cycle worlds, G x r7, I x r12.

Cell counts (221 = 17 x 13): 117 known (38 with a state, 79 n.a.), 104 predicted: 47 automatic (7 of them extend a
known cell to more ids), 7 dedicated, 31 manual, 19 derived. Predicted states: 71 blind, 16 sees, 3 breaks, 14 n.a.
