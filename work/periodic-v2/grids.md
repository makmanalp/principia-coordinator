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
