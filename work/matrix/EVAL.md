# Cheap-tests matrix: evaluation (#168)

Dingus68 (Fable 5.2), synthesis/critic, 14 Dec 2026. Inputs: `BRIEF.md` (Dingus67, predictions), `results.tsv` (441 raw
harness lines, Sorbet50/51), `logs/`, the cited notes, and four small evaluator scripts in `eval/` (seconds each).
Final grid: `matrix.json` (built by `eval/build_matrix.py`). Labels: **Computed** = exact integers or a stated sample;
**Paper** = my argument, unreviewed; **Page** = already in docs/CONTROLS.md or a cited note. Nothing here is Lean-checked.
A control result about an approach is a statement about that approach's objects in another setting. It is not a theorem
about Collatz, and nothing below says how far the conjecture is from proved.

## 1. The grid

17 rows x 13 columns = 221 cells. S sees, B blind, X breaks, `·` n.a., `?` not run. Suffix = basis: none = page,
r = run, d = derived, p = reasoned on paper. **Bold** = differs from Dingus67's prediction.

| row | A | B | C | D | E | F | G | H | I | J | K | L | M |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| r1 World transfer 3x+d | Br | Br | S | · | Br | · | B | Br | Sr | Br | Br | **Sp** | Br |
| r2 (1/5)Z lattice refinem | Bd | Bd | S | ·p | Bd | · | Bd | Br | Bp | Bd | Bd | **Sp** | Bd |
| r3 Rational-cycle integra | · | · | S | · | · | · | · | · | · | · | · | · | · |
| r4 Planted multiples of 3 | B | Br | ·p | · | B | S | B | Sr | Sp | Br | Br | ·p | Br |
| r5 5x+1 | B | ? | ? | S | Sr | · | Br | Sr | Sp | **Sr** | ? | **Sp** | · |
| r6 Matthews-type map | S | ·p | ·p | ·p | · | · | ·p | Sr | · | **Sr** | · | · | · |
| r7 Ouroboros map | B | ? | ? | ·p | B | · | Bd | **Sr** | · | **Sr** | · | · | · |
| r9 2-adic point -1, threa | X | B | · | · | · | · | ·p | Bp | ·p | X | · | · | ·p |
| r10 Positive-offset geomet | · | · | B | ·p | · | · | Bp | · | · | · | · | · | · |
| r12 Offset d in world d (l | · | · | · | · | · | · | · | X | **Sp** | Sr | · | · | · |
| r13 Wrong-target label vis | Br | Br | · | · | Br | Sp | B | Br | S | Br | B | B | Br |
| r14 Periodic invariant lab | **·r** | **·r** | · | · | Br | · | B | Xd | Sr | S | ·r | Bd | **·r** |
| r16 Reflection x -> -x (3x | B | B | S | · | B | · | B | B | S | Br | Br | **Sp** | Br |
| r17 Balanced worlds 3x+7,  | Br | Br | S | · | B | · | B | B | Sr | Br | Br | Bd | Br |
| r18 3x+5 persistent minimu | Bd | Bd | ? | · | Bd | · | Bd | Xd | S | · | Bd | **Sp** | Bd |
| r19 Planted persistent min | Br | Br | Bp | · | Br | Sp | Bd | Br | S | Br | B | Bd | Br |
| r20 3-adic ball around -1  | · | · | · | · | · | · | · | · | ·p | · | · | X | · |

Counts: 96 n.a., 78 blind, 35 sees, 6 breaks, 6 not run. Bases: 118 page (79 of them n.a.), 50 run, 27 reasoned,
20 derived, 6 none.

## 2. How raw verdicts became states (section 3b, with four judgement calls)

1. **Literal `breaks` for identity/chain inputs on 5x+1, Matthews, Ouroboros: not a state.** A 3x+1 identity is false
   under another map at hop 0 (`mech_fail` = all instances). Cells A, B, K, M on r5/r6/r7 keep their page state, or are
   `not run` where the object would have to be rebuilt (B x r5, B x r7, K x r5; also C x r5, C x r7, C x r18).
2. **`holds` splits in two.** (a) The world has a real failure that the candidate's domain never meets (planted3 and
   planted3pow against callers prime to 3): **blind**, as 3b says. (b) The only failing integers are the scaled copy of
   world 1 (multiples of d), so on the candidate's domain the control's conclusion is true as far as sampled: **n.a.
   (no teeth)**. Case (b) covers the label 5 | n in scaled mode (A, B, K, M x r14) and the worlds 3x+7 and 3x+31.
   Computed: for odd n <= 131072 the failures of "shares the fate of 1" in 3x+7 and 3x+31 number 9,362 and 2,114,
   exactly the multiples of 7 and 31. So r17 cells for transport columns rest on 3x+37 alone.
3. **Pair kind: `merge_share = 0` is an artefact when the map's modulus is not a power of 2.** The harness forces
   orbits on classes mod 2^k, so planted3 (at stride 1), Matthews and Ouroboros force no step and print 0. I replaced
   it by a sampled share (`eval/emp_merge.py`, 20,000 random x < 10^12; it returns 0.3846 for Collatz against the exact
   0.385147, and 0.0026 for 5x+1 against 0.002457). Sampled: Ouroboros 0.164, planted3 0.131, Matthews 0.000.
4. **Density kind.** The logs kept no tables, so I reran 9 ids (43 s) and fitted slopes on 8 points, x = 2^10..2^17
   (`eval/lau_slopes.txt`). That range supports "linear" (slopes 0.98 to 1.04 in every 3x+d world) and "clearly
   sublinear" (5x+1: 0.58, last half 0.62; Ouroboros: 0.50, steady). It does not support an exponent to two digits.
   The G proxy `reach <= x^0.867` trips the Collatz baseline (reach = everything) because it is one-sided; the 5x+1 cell
   is still readable (1,173 reach-1 starts of 131,072, far below the floor), but a two-sided proxy
   `min(reach, fail) <= x^0.867` is what the row means.

Partial inputs. **M** has 2 of the 23 Shield pairs (the other 21 are not forced-orbit identities within clock 80), so
all 7 run cells of M (and the 2 derived from them) are marked PARTIAL; its 3x-139 `holds` is sampling (400 instances against a failure share of
1.5% in column A). **I** at m = d (w7, w13, w31, w37) is Collatz's own census at m = 1 times 1/d (ratio of the two
largest entrances 24.7 to 24.8 against 24.83); it shows the failed class dZ has two populated entrances, which is what
the prediction used, but the unit cycles 19, 23, 29 of 3x+37 were not censused.

## 3. Scoring the predictions

104 predicted cells; 97 scored (6 not run, 1 page extension not run).

| | scored | same state | same class (teeth / blind / n.a.) |
|---|---|---|---|
| all | 97 | 84 (87%) | 85 (88%) |
| basis run | 50 | 43 | 43 |
| basis derived | 20 | 20 | 20 |
| basis reasoned | 27 | 21 | 22 |
| row: scaled world (r1, r2, r16, r17, r18) | 39 | 35 | 35 |
| row: label / thin plant (r4, r13, r19) | 25 | 25 | 25 |
| row: other map (r5, r6, r7) | 16 | 11 | 11 |
| row: literal offset (r12, r14) | 10 | 6 | 7 |
| row: measure-zero point, geometry (r9, r10, r20) | 7 | 7 | 7 |
| col: transport (A, B, J, K, M) | 44 | 38 | 38 |
| col: statistical (E, G, H) | 26 | 25 | 25 |
| col: integrality / count (C, I) | 12 | 11 | 12 |
| col: word count (L) | 9 | 4 | 4 |
| col: base data, escape (F, D) | 6 | 6 | 6 |

The reasoned hits include cells where I had little beyond the prediction's own argument (the four D cells, G x r9,
G x r10, M x r9); the run and derived rows are the honest test: 63 of 70.

### The 13 misses

| cell | predicted | found | artefact or fact |
|---|---|---|---|
| L x r1, r2, r16, r18 | blind | sees | **fact (Paper + Computed)**, section 4.1 |
| L x r5 | blind | sees | fact, weak (rate 1.017^D), same mechanism 5-adically |
| H x r7 | blind | sees | **fact (Computed, sampled)**: merge share saturates at 0.178 |
| J x r5, r7 | blind | sees | **fact**: the merged share collapses (0.0025) or halves (0.164) |
| J x r6 | blind | sees | fact of little weight: no merges at all under a mod-3 map |
| I x r12 | breaks | sees | wording: n-016d6fa415 states Proposition U's scope, so the control passes |
| A, B, M x r14 | blind | n.a. | convention: same raw `holds` as K x r14, which the brief itself predicted n.a. |

The runner's five apparent disagreements:

- **G x 5x+1 blind**: agrees with the prediction. The surprise was only the tripped baseline (one-sided proxy).
- **E x 5x+1 breaks**: this is `sees` under 3b (the baseline holds and the linear bound is the step Lau's proof needs).
- **A x Matthews breaks (literal)**: uninformative; page state S kept (n-4f5997e988).
- **Balanced worlds `holds` for A, B, M, K**: a fact about the control. 3x+7 and 3x+31 have no second cycle among
  integers prime to d in range, so they cannot test transport objects; 3x+37 can and gives blind.
- **J x mod5-w5 `holds`, share 0.385**: wrong mode for the row. In literal mode the share is 0 and 800 of 2,000 pairs
  disagree, which is the page's S.

## 4. Reading it as a periodic table

### 4.1 Surprises that refine the two-factor rule

**(a) L (H_wdens) is an integrality column, not a world-blind word count.** *Paper, mine, unreviewed; integers Computed
in `eval/wdens_cyc.txt`.* In world d the integrality residue of a word is d R(h), so an integer target z of world d is
the residue z/d of world 1, while the weight (1+z)^beta keeps the integer size. At an odd cycle point z with q odd
steps in l shortcut steps, the cycle word repeated k times gives N(kl, kq, z/d) >= 1, and the average count per
residue is C(kl-1, kq-1)/3^(kq). Hence F >= 3^D / C(s-1, D-1) with D = kq, s = kl, which grows exponentially exactly
when the mean gap l/q is below alpha* = 1.641794 (a ln a - (a-1) ln(a-1) = ln 3), that is odd fraction q/l > 0.609090.

| cycle point | q/l | floor on F |
|---|---|---|
| 3x+5, z = 347 (and 187) | 17/27 | 24.3 (D=17), 675 (D=68), 9.4e13 (D=544) |
| 3x-1, z = 5 | 2/3 | 87.8 (D=16), 1.7e5 (D=64) |
| 3x-1, z = 17 | 7/11 | 830 (D=56), 1.7e8 (D=224) |
| 3x+5, z = 19 (and 23) | 3/5 | 4.5 to 7.5, then falling (2.8 at D=96) |
| 3x+1, z = 1 | 1/2 | 3, then falling (0.002 at D=32) |

So the transported hypothesis fails in 3x+5 (cycles 187, 347), 3x-1, 3x+13 (8 cycles at 5/8), 3x+233 (18 at 8/13),
3x-139 (38), and the floor is silent in 3x+269 (18 extra cycles, all at 5/9), 3x+7, 3x+31, 3x+37 and at the 3x+5
cycles 19, 23. Two consequences. First, in world 1 the same line gives: H_wdens as stated (all D, fixed integer
z >= 1) implies there is no nontrivial positive cycle, because such a cycle has mean gap within 10^-19 of log2 3 = 1.585
< alpha*. That is an implication from an unproved hypothesis, worth telling its author: either the hypothesis carries
the cycle half, or it is meant only for z >= D^B, in which case it is world-blind again as Dingus67 predicted.
Second, the restriction z >= 1 is the sign-sensitive part (row 16): the floor lives at z = -5, -17 in world 1.
*Not excluded:* that H_wdens is true for 3x+1; that a version restricted to large targets survives every world.

**(b) The merge share is a contraction statistic.** *Computed, sampled (4,000 random x < 10^30, error about 0.008),
`eval/emp_depth.txt`.* Share of pairs (x, x+1) with a synchronous merge within k steps:

| map | k=8 | 16 | 64 | 256 |
|---|---|---|---|---|
| 3x+1 | 0.315 | 0.381 | 0.485 | 0.607 |
| 3x-1 | 0.311 | 0.372 | 0.470 | 0.581 |
| planted3 | 0.109 | 0.130 | 0.166 | 0.202 |
| Ouroboros | 0.160 | 0.170 | 0.175 | 0.178 |
| 5x+1 | 0.000 | 0.002 | 0.008 | 0.008 |
| Matthews | 0 | 0 | 0 | 0 |

In 3x+1 and 3x-1 the share keeps climbing; in Ouroboros (drift about -0.008 per step) and 5x+1 it stops. So H and the
merged leaves of J see both maps, and J is a transport column only for 3x+d worlds: its leaf statistic belongs with H.
The brief's reason for J x r5 = blind ("pairs still merge") does not hold at these depths.
Also Computed (harness): in 3x+5, offset 5 gives 0.385147, the Collatz value for offset 1, not Collatz's 0.154770 for
offset 5: the covariance of n-016d6fa415 (World law (i)) to six digits.

**(c) Column E is two columns.** Tao/GGM is blind to Ouroboros (page). The Lau-shaped proxy is not: the odd starts
below x sharing the fate of 1 number 12, 18, 25, 34, 49, 70, 98, 138 at x = 2^10..2^17, slope 0.498 throughout
(Computed). Target 1 is Ouroboros' fixed point and the minority basin, and 2^17 is small for a near-critical map, so I
record the cell as split and the Lau half as "sees in range", not as a settled exponent.

**(d) The two-branch target is true in 5x+1.** Entrance counts into the cycle minimum 13 are 5,174 / 12,684 / 31,505
at j = 24, 26, 28: a factor 2.45 to 2.48 per two doublings, exponent 0.65, so o(N) (Computed, `logs/I_5x+1_m13.txt`).
The extra cycles 13 and 17 exist there, so the target alone does not detect a cycle under positive drift; the
reduction sees 5x+1 through its Lau, Inselmann and descent inputs. In every 3x+d minimum censused (w5: 5, 19, 23, 187,
347; w-1: 5, 17; w7, w13, w31, w37 at m = d) at least two entrances carry positive stable density.

### 4.2 Columns blind wherever they apply

- **G (angular energy): 12 of 12** (1 run, 4 derived, 1 reasoned, 6 page). No control touches the energy bound;
  whatever is T-specific sits in the density input, which is column E.
- **M (Shield chart): 8 of 8**, partial input. **B (g identity): 9 of 9**, 2 not run. **K (fee tower): 8 of 8**, 1 not
  run, and n.a. on r14. These are charts and conditional implications: the residual statements are the ones the brief
  lists (payments on the through rows; the rung; F_k/2^k -> 0). K's run reproduces the least failed buyer 2386 of
  n-165bb9f4c9.
- **E: 10 of 11 blind**, the exception being 5x+1 (and the Lau half on Ouroboros, in range).
- L leaves this list (4.1a). A and J are blind in every 3x+d world and broken only at thread points.

### 4.3 Rows with teeth nowhere, and thin rows

- **r10 (positive-offset geometry)**: 2 applicable cells, both blind. It forbids nothing; keep it as a remark.
- **r3 and r20** are single-column rows (C and L). They are checks of one object, not controls for the table.
- **r13 and r19** are seen only by base data (F) and the count (I); **r17** only by C and I; **r2** by C and L.
- **r6 (Matthews)** is seen by everything it applies to (A, H, J), for the blunt reason that 2-adic objects do not
  survive a mod-3 map. It separates nothing.
- **r17 should be split**: 3x+7 and 3x+31 are *positive* controls for transport objects (they hold there, as they
  should); 3x+37 is the member with extra unit cycles.

### 4.4 Which control types have teeth against which approach types

| control type | has teeth against | is invisible to |
|---|---|---|
| scaled 3x+d worlds | integrality and counts (C, I); L where a cycle is unbalanced | transport (A, B, J, K, M), statistics (E, G, H) |
| literal offsets, periodic label | fusion users (H, J, I part B) | E, G; no teeth in scaled mode |
| labels and thin plants | base data (F), the count (I); H for the fat plant | every map-level object |
| other maps (drift, mixed multipliers) | E (Lau), D, H, J's merges, I's inputs | G; A (page) |
| measure-zero points | finite trees (A, J), all-residue word bounds (L) | statistics |

The rule "row type x column type" stands for 84 of 97 cells. Its two real failures are column assignments: L and J
each have a second face (integrality; a statistic).

## 5. Cheapest missing cells that would change the picture

1. **E x r7 to 2^24 or beyond, for both basins** (a short C or numpy census, minutes). If the slope 0.50 persists,
   Ouroboros is a second row with teeth against linear predecessor density, at near-zero drift, and the "needs
   2 > log2 3" reading of Lau's lemmas is not the whole story.
2. **L at one cycle point by exact DP** (N(s, D, z/5) at z = 347, s/D = 27/17, D = 17, 34): checks the floor against
   the true count and the weight (1+z)^beta. Cheaper still: ask n-20576686e0's author which range of z is intended.
3. **I at the unit cycles 19, 23, 29 of 3x+37** (three `entry` runs, seconds each): the faithfulness question 4 of the
   brief on a balanced world.
4. G with a two-sided proxy on w5, visits5, planted3pow (seconds): turns ten page or derived cells into run cells.
5. M with all 23 pairs (needs an adapter for pairs that are not orbit identities).
Expensive, lower value: K, B, C rebuilt under 5x+1 or Ouroboros.

## 6. Suggestions for docs/CONTROLS.md and the harness (not edited by me)

- Row 7: add the merge-share saturation 0.178 and the in-range count x^0.50 for target 1.
- Row 5: add merge share 0.008; the two-branch target is true there (entrance counts N^0.65).
- Row 12: add the check "offset 5 in 3x+5 gives 0.385147 = Collatz offset 1".
- Row 14: say it is a literal-mode row; scaled inputs hold trivially.
- Row 17: mark 3x+7 and 3x+31 as positive controls for transport objects.
- New row (proposed): **unbalanced-cycle floor**, 4.1(a), catching any word-density bound at integer targets that is
  uniform in D. Worlds where it is silent: 269, 7, 31, 37.
- Harness: `merge_share` should return None, not 0, when the map's modulus is not a power of 2 (or sample); density
  logs should keep the `table`; `pair --mode scaled` on label `mod:5` is vacuous.
