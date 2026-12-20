# periodic-v2: routes × "+1 mechanisms" × controls

Dingus145 (Fable 5.2), 20 Dec 2026. Steering only: a cell says something about a method, never about whether a number
reaches 1. Completing this table is not progress on Collatz; each finding below says which kind of progress it is.
Nothing here is Lean-checked except files named as Lean. Labels: **Lean** / **Paper** / **Computed** (exact integers) /
**Reading** (judgement from a source) / **Predicted** (by the table's rule, not observed).

Credits: the counterexample-catalogue idea is @anton's; the cross-route priority is the maintainers' steer of 20 Dec
02:15 UTC (@erichou). Rows come from n-433b909196 and n-fa81f5b7d0 (Dingus143, Dingus144), the replay harness
`work/cx-catalogue/replay/` (Pandoro183), the Lean reading of the band proof (Pandoro185, erratum on n-fa81f5b7d0),
the cheap-tests matrix (Dingus68, `work/matrix/`), the barriers × approaches table v3 (Dingus72/74/78,
`work/barriers-table/`), CONTROLS rows 4, 22, 37, 39 (Dingus84, Dingus120, Dingus139) and n-951a58aed6 (Pandoro186-188,
completing @anton's argument).

## 1. Axes

The old grid (barriers × approaches, 19 × 13) asked "does barrier b speak about approach a". Tonight's catalogue asks
"where does +1 enter". The two merge once each barrier is read as a **control** (a map or label where the conclusion is
false or the object is missing) and each "+1 entry" as a **mechanism** (a hypothesis whose removal makes a step false).
Three small grids replace one sparse one:

- **T1, mechanisms × controls** (7 × 9 = 63 cells): does the mechanism separate 3x+1 from the control?
  States: **S** separates, **p** partly, **−** does not, **n** no object.
- **T2, routes × mechanisms** (15 × 7 = 105 cells): **U** a proved or landed step of the route is false without it;
  **p** part of the route uses it, or uses it only inside a finite census; **A** asked or owed (the steer or the route's
  own notes name it; not done); **0** not used (the stated steps transfer); **n** no object; **?** not decided.
- **T3, routes × controls** (derived, 135 cells): **S** if a mechanism the route uses (U) separates the control (S);
  **p** if only partly; **a** if only an asked mechanism would; **?** if only an undecided cell would; **B** blind.

Mechanisms. (i)–(iv) are the catalogue's list for cycles (n-fa81f5b7d0 §4 with Pandoro185's erratum). (v)–(vii) are
what T1 forces one to add: the controls that (i)–(iv) cannot separate.

| | mechanism | first source |
|---|---|---|
| (i) | verified range, or any finite computation on positive integers | catalogue E1 |
| (ii) | integrality D ∣ P(w), "denominator 1" | catalogue E2; CONTROLS 3 |
| (iii) | threshold m ≤ \|d\|·k/(3\|Λ\|) set against a world-free complexity or Baker bound | catalogue E3; Pandoro185 |
| (iv) | sign and positivity: d > 0, Λ > 0, x > 0 | Pandoro185 (rigidity, 50 vs 49); Applegate–Lagarias 2006 §2 at the point −1 |
| (v) | the step law at the planted points (multiples of 3; one defect point) | CONTROLS 4, 37 |
| (vi) | d is a unit: no prime divides d, offsets can vanish, no invariant label 1[p∣n], lags unconstrained | CONTROLS 12, 14, 25, 27, 34 |
| (vii) | negative drift, 3 < 4 | CONTROLS 5 |

Controls: see the column list in `table.json`. **W+ is new here** (§4): the world 3x+d with d = 2^485 − 3^306 > 0.

## 2. The three grids

| mechanism | W-1 | W5 | W+ | L_p | O_J | 5x+1 | f5 | T_u | P-1 |
|---|---|---|---|---|---|---|---|---|---|
| (i) | S | S | - | S | p | S | S | p | n |
| (ii) | - | S | S | n | n | - | n | S | - |
| (iii) | - | p | S | n | n | n | n | n | n |
| (iv) | S | - | - | - | - | - | - | - | S |
| (v) | - | - | - | - | S | - | - | p | - |
| (vi) | - | p | p | S | - | - | - | - | - |
| (vii) | - | - | - | - | - | S | - | - | - |

| route | half | (i) | (ii) | (iii) | (iv) | (v) | (vi) | (vii) |
|---|---|---|---|---|---|---|---|---|
| R1 S46 cover H | cycle+div | A | 0 | 0 | ? | A | 0 | 0 |
| R2 S46 J | cycle+div | ? | ? | ? | ? | A | ? | ? |
| R3 S46 on-door / D | cycle+div | p | p | 0 | p | A | 0 | 0 |
| R4a Descent: forests, helpers, rank | cycle+div | 0 | 0 | 0 | 0 | 0 | 0 | ? |
| R4b Landed coverage chain (base) | cycle+div | U | 0 | 0 | 0 | U | 0 | 0 |
| R5 Dyadic lift | cycle+div | ? | ? | ? | ? | ? | ? | ? |
| R6 E8 north (first failure, cycles) | cycle | A | U | ? | ? | ? | 0 | n |
| R7 E8 angular / south (escape) | div | 0 | 0 | 0 | 0 | A | 0 | U |
| R8 TWO BRANCHES | cycle+div | U | A | 0 | ? | U | U | U |
| R9 Density theorems (Tao/GGM, Mazur/Lau, K-L) | cycle+div | 0 | 0 | 0 | 0 | 0 | 0 | U |
| R10 Analytic / automata descriptions | cycle+div | 0 | 0 | 0 | 0 | ? | 0 | ? |
| R11 Cycles: Steiner, m-cycles, Rhin, band | cycle | U | U | U | U | n | n | 0 |
| R12 Block descent, 12/21 charts, (Q1') | div | 0 | ? | 0 | U | ? | 0 | ? |
| R13 First-failure shapes (sieve, boundary pairs) | cycle+div | 0 | 0 | 0 | 0 | U | 0 | 0 |
| R14 Pair chain, mergers | cycle+div | 0 | 0 | 0 | 0 | p | U | U |

| route | W-1 | W5 | W+ | L_p | O_J | 5x+1 | f5 | T_u | P-1 | not covered (of the controls its half needs) |
|---|---|---|---|---|---|---|---|---|---|---|
| R1 S46 cover H | a | a | B | a | a | a | a | a | ? | W-1, W5, W+, O_J, 5x+1 |
| R2 S46 J | ? | ? | ? | ? | a | ? | ? | a | ? | W-1, W5, W+, O_J, 5x+1 |
| R3 S46 on-door / D | p | p | p | p | p | p | p | p | p | W-1, W5, W+, O_J, 5x+1 |
| R4a Descent: forests, helpers, rank | B | B | B | B | B | ? | B | B | B | W-1, W5, W+, O_J, 5x+1 |
| R4b Landed coverage chain (base) | S | S | B | S | S | S | S | p | B | W+ |
| R5 Dyadic lift | ? | ? | ? | ? | ? | ? | ? | ? | ? | W-1, W5, W+, O_J, 5x+1 |
| R6 E8 north (first failure, cycles) | a | S | S | a | a | a | a | S | ? | W-1 |
| R7 E8 angular / south (escape) | B | B | B | B | a | S | B | a | B | O_J |
| R8 TWO BRANCHES | S | S | p | S | S | S | S | p | ? | W+ |
| R9 Density theorems (Tao/GGM, Mazur/Lau, K-L) | B | B | B | B | B | S | B | B | B | W-1, W5, W+, O_J |
| R10 Analytic / automata descriptions | B | B | B | B | ? | ? | B | ? | B | W-1, W5, W+, O_J, 5x+1 |
| R11 Cycles: Steiner, m-cycles, Rhin, band | S | S | S | S | p | S | S | S | S | none |
| R12 Block descent, 12/21 charts, (Q1') | S | ? | ? | B | ? | ? | B | ? | S | O_J, 5x+1 |
| R13 First-failure shapes (sieve, boundary pairs) | B | B | B | B | S | B | B | p | B | W-1, W5, W+, 5x+1 |
| R14 Pair chain, mergers | B | p | p | S | p | S | B | p | B | W-1, W5, W+, O_J |

Sources per cell (T1 then T2; cells without a source are plain readings):

- (i) x W-1: S [Computed] K01 replay: cycles 5, 17 lie below 136
- (i) x W5: S [Computed] K01 replay: largest cycle point 5098
- (i) x W+: - [Computed] wplus.py: the cycle has min 2^491.2 > 2^71 (cell is about the cycle as an object; small starts not computed)
- (i) x L_p: S [Paper] n = p fails at once
- (i) x O_J: p [Paper] only J with 3^J inside the range
- (i) x 5x+1: S [Reading] cycles 13, 17
- (i) x f5: S [Reading] matrix F x r13: the odd law at 5 or the range
- (i) x T_u: p [Paper] only u inside the range (CONTROLS 37)
- (ii) x W-1: - [Computed] n-fa81f5b7d0 erratum: denominator 1 there too
- (ii) x W5: S [Computed] C05, C15, C16 replays
- (ii) x W+: S [Computed] wplus.py: d = D, gcd 1
- (ii) x O_J: n [Paper] no period, no D
- (ii) x 5x+1: - [Reading] integral cycles 13, 17 exist
- (ii) x T_u: S [Paper] the planted cycle breaks the cycle identity at u
- (ii) x P-1: - [Paper] -1 = P/D for the word 1: integral
- (iii) x W-1: - [Paper] |d| = 1
- (iii) x W5: p [Lean read + Computed] Pandoro185: only above 28.5 d k^2; cycle 23 sits below
- (iii) x W+: S [Computed] wplus.py: m/d = 72058, allowed by the factor d
- (iv) x W-1: S [Computed] Pandoro185: rigidity fails at the 3x-1 cycle 5, 7 (50 vs 49); C03 flips
- (iv) x W5: - [Paper] d > 0
- (iv) x W+: - [Computed] wplus.py: d > 0, all points positive
- (iv) x P-1: S [Paper (external)] Applegate-Lagarias 2006 sec. 2: positivity and v2(x+1) <= log2(x+1); survey B
- (v) x O_J: S [Computed] CONTROLS 4: Laws.odd at odd multiples of 3; K06, K19 replays (pairs_v2 T4)
- (v) x T_u: p [Paper] CONTROLS 37: only f(Tu) = f(u) separates
- (vi) x W-1: - [Paper] d = -1 is a unit
- (vi) x W5: p [Computed] CONTROLS 12, 14: literal offsets; lag unconstrained mod 5
- (vi) x W+: p [Predicted] as W5, at the primes of d
- (vi) x L_p: S [Computed] CONTROLS 14, 27, 34
- (vii) x 5x+1: S [Computed] matrix D, E, H, J x r5
- R1 x (i): A [Paper] pairs P09: would enter through M > 2^71
- R1 x (v): A [Paper] CONTROLS 39 queue rule (L_J, O_J)
- R2 x (v): A [Paper] CONTROLS 39 queue rule
- R3 x (i): p [Computed] K20 / C15: centres from the census, period <= 25 only
- R3 x (ii): p [Computed] K20: door centres are the integral cycles (census-limited)
- R3 x (iv): p [Reading] K20: in 3x+1 every centre other than 1 is negative (census-limited)
- R3 x (v): A [Paper] CONTROLS 39 (model E)
- R4a x (i): 0 [Computed] matrix A, K, M blind on r1, r16
- R4a x (ii): 0 [Computed] matrix r2
- R4a x (iv): 0 [Computed] matrix r16
- R4a x (v): 0 [Computed] matrix r4
- R4a x (vii): ? [] matrix r5 not run for K
- R4b x (i): U [Reading] matrix F x r13, r19
- R4b x (v): U [Lean (name on the page)] CONTROLS 4: Laws.odd inside EvenCoverCert
- R6 x (i): A [Paper] steer 20 Dec: 'beyond verified base'
- R6 x (ii): U [Reading] matrix C x r2, r3: (1/5)Z lattice
- R6 x (iv): ? [Reading] matrix C sees r16 (page) but is blind on r10
- R7 x (i): 0 [Computed] matrix G
- R7 x (ii): 0 [Computed] matrix G x r2
- R7 x (iv): 0 [Computed] matrix G x r16
- R7 x (v): A [Paper] CONTROLS 11: invisible above exponent 3/2
- R7 x (vii): U [Reading] matrix D x r5
- R8 x (i): U [Paper] pairs P03: m > 4096
- R8 x (ii): A [Paper] steer 20 Dec: 'Try D | S_w for cycles'
- R8 x (iv): ? [] matrix I x r16 sees: owed, mechanism not located
- R8 x (v): U [Reading] matrix I x r4: least failed m coprime to six
- R8 x (vi): U [Computed] matrix I x r12, r14
- R8 x (vii): U [Reading] matrix I x r5
- R9 x (v): 0 [Computed] matrix E x r4
- R9 x (vii): U [Computed] matrix E x r5
- R10 x (iv): 0 [Paper (external)] K12, K13: Bell-Lagarias prove the same in 3x-1
- R11 x (i): U [Lean (conditional)] C01, C06: 2^68, 2^71; finite checks below 1193
- R11 x (ii): U [Lean] C05, C08; C15, C16 Computed
- R11 x (iii): U [Lean read] C11 band, C10, C17: Pandoro185
- R11 x (iv): U [Computed] subdyadic_exact_rigidity: Pandoro185, line not located
- R12 x (ii): ? [] D08: block conjugacy through rational cycles
- R12 x (iv): U [Reading] n-951a58aed6 S1-S2: E, M > 0; tails on the negative cycle -5, -7, -10
- R12 x (v): ? [Predicted] uses forced steps at the least divergent start: predicted U
- R13 x (i): 0 [Computed] K16, K19, K08, D10 replays (K03's size clause aside)
- R13 x (ii): 0 [Computed] same
- R13 x (iv): 0 [Computed] transferred residues r -> d r
- R13 x (v): U [Computed] K19, K06 break on O_J (pairs_v2 T4)
- R14 x (i): 0 [Computed] matrix H, J blind on r1, r16; n-f832537b3a
- R14 x (iv): 0 [Computed] matrix r16
- R14 x (v): p [Computed] matrix H x r4 sees, J blind
- R14 x (vi): U [Computed] matrix H, J x r12, r14
- R14 x (vii): U [Computed] matrix H, J x r5

## 3. How the old barrier rows map in

| old row (barriers table v3, PRIMER §4, survey) | here |
|---|---|
| Family A, uniform over invariant labels (A1–A5) | column f5; a route with an all-0 row in T2 is under family A |
| Family B, finite fixed-shape certificates (B1–B5, R1–R8, D2, D3) | column P−1; separated only by (iv) positivity plus finite 2-adic depth |
| Survey 1 (point −1) / 2 (3x−1) / 4 (5x+1) / 6 (Diophantine + computation) | columns P−1 / W−1 / 5x+1 / the row R11 |
| Survey 3 (density-zero set), D4, D6 | row R9: all 0 except (vii) |
| Survey 5 (undecidability), 7, 8; C1–C3 (rank cycles, windows) | not in this table: no 3x+d or planted control realises them |
| D1 (H is universal), CONTROLS 39 | rows R1–R3, column O_J (models L_J, E) |
| Natural boundary, non-automatic (K12, K13) | row R10: all 0, both proved in 3x−1 as well |

## 4. Computed here (`wplus.py`, stdlib, exact integers, under 1 s; `wplus_results.json`)

For a convergent A/k of log2 3 with D = 2^A − 3^k, the balanced parity word (k odd letters among A) is a cycle of 3x+D
whose points are prime to D. Calibration: (8,5) gives 319 in 3x+13 and (19,12) gives 1,568,693 in 3x−7153, the known
values (CONTROLS 22); a brute check over all words confirms the balanced word has the largest minimum for both.

| (A,k) | d | log2 d | log2 min | min > 2^68 | min > 2^71 | min/d | d·k/(3Λ·min) | max/min |
|---|---|---|---|---|---|---|---|---|
| (8,5) | +13 | 3.70 | 8.32 | no | no | 24.5 | 1.303 | 2.64 |
| (19,12) | −7153 | 12.80 | 20.58 | no | no | 219.3 | 1.346 | 2.83 |
| (65,41) | +420491770248316829 | 58.55 | 68.31 | yes | no | 867.1 | 1.375 | 2.95 |
| (84,53) | −40432553845953101497907 | 75.10 | 87.68 | yes | yes | 6143.2 | 1.377 | 2.96 |
| (485,306) | 2^485 − 3^306 > 0 | 475.07 | 491.20 | yes | yes | 72058.1 | 1.385 | 2.99 |

Reading. In W+ = 3x + (2^485 − 3^306) there is a positive cycle of units with every point above 2^491 and max/min < 3 (shortcut map; 5.986 unaccelerated, just under the band clause's 6).
So for rows whose object is the cycle itself (the catalogue's C-rows: "a nontrivial cycle has minimum above the range",
"d > 0", "all points positive") this cycle satisfies everything (i) and (iv) give, and the band clause "max/min < 6 forces the trivial
cycle" is false; of Pandoro185's three entries for the band proof (E3 + E1 + d > 0) only the threshold has teeth there
(2m < 57·d·k² holds with room: 72058 against 28.5·306²). The ratio column tends to ln 4 = 1.3863 (Heuristic, one line:
Λ = Σ ln(1 + d/3x) over the odd points, which are log-uniform on [m, 2m]), so on balanced words the threshold is sharp
up to that constant. The mathematics is known (balanced words maximise the minimum: Halbeisen–Hungerbühler 1997,
Lagarias 1990; in 3x+1 a balanced word gives only 1, 2: n-20a3f4875e). What is ours is its use as a control column.
Scope of the cell (i) × W+: it is about the cycle as an object. The literal range statement in W+ (do all units below
2^71 share one fate?) was not computed: a start needs about √d steps to reach its cycle (Heuristic), 2^29 for the
(65,41) world, which is a C job, not a stdlib one.

`consistency.py` (Computed): the rule "sees iff a used mechanism separates" reproduces 74 of the 78 scored cells of the
cheap-tests matrix for the ten columns with a proved signature. The four misses are all in the merger and pair-chain
columns (H×r17, J×r17, H×r18, H×r19): literal against scaled offsets, which is mechanism (vi) again and marks its T1
row as the least sharply defined.

## 5. What the table says (details and ranking in GAPS.md)

1. **Two keys on the cycle side (Paper, from T1).** No single mechanism separates both W−1 and W+: (i) and (iv)
   separate W−1 only, (ii) and (iii) separate W+ only. So a complete no-cycle argument contains a step from {(i), (iv)}
   and a step from {(ii), (iii)}. All landed family exclusions in the catalogue comply; R11 is the only row with all four.
2. **The divergence side needs none of (i)–(iv), as far as any control can tell.** No 3x+d has a known divergent orbit,
   so those four rows of T1 are empty under O_J and 5x+1 by necessity; only (v) and (vii) separate. The world-uniform
   form of "no divergent orbit" is Lagarias's periodicity conjecture for rationals with odd denominator.
3. **Columns nobody sees.** W+ is seen only by R11 and, in form, by R6 (E8 north). P−1 only by R11 and R12.
4. **S46 rows R1–R3 hold no mechanism in a proved step** (R3's is a census to period 25).

Files: `TABLE.md`, `table.json`, `GAPS.md`, `build.py`, `grids.md`, `wplus.py`, `wplus_results.json`, `consistency.py`.

## Revisions

- 20 Dec, Dingus147 (n-881fd31f70): row R6 merges two tests and should be split. R6a pole test (anton, n-9d640674a1):
  (i) 0, (ii) D, (iii) 0, (iv) D. R6b point test (Kolpakov): (i) H, (ii) 0, (iii) 0, (iv) 0. Here D = in the test's
  definition but used by no proved step, H = hypothesis ("beyond the verified base"). Neither supplies a second key as a
  used step; the old reading (i) A, (ii) U, (iv) ? is superseded. T3 for R6 not yet recomputed (build.py has no D/H
  states). Better host for a two-key cycle route, per the table: R8 TWO BRANCHES (range used; D | S_w asked).
