| id | statement | 3x+1 | 3x+5 | 3x-1 | 5x+1 | R | special input | tier |
|---|---|---|---|---|---|---|---|---|
| K01 | non-reaching start: unbounded, or a cycle of period > 40327 above 2^27 | holds [L] | FAILS: cycle 19, period 5 [C] | FAILS: cycle 5, period 3 [C] | FAILS: cycle 13, period 7 [C] | FAILS: cycle 23, period 13 [C] | F1 | 3x+1 |
| K02 | tail minima above 2^68 with no early coefficient stop (cond. on 2^68) | holds [L, cond.] | FAILS: 19 [C] | FAILS: 5 [C] | FAILS: 13 [C] | FAILS: 23 [C] | F1 | 3x+1 |
| K03a | a tail minimum above 10^6 exists (nonconvergent_min, first clause) | holds [L] | FAILS: all extra-cycle points <= 5098 [C] | FAILS: <= 136 [C] | FAILS: <= 208 [C] | FAILS: <= 164 [C] | F1 | 3x+1 |
| K03b | a K-step minimum m >= 2^K lies in survivors(K) mod 2^K (mem_survivors) | holds [L] | holds literally at 19, 23 (K=4, first stop h=5); transferred m >= |d| 2^K holds on all 8798 bed cycles [C] | holds [C] | n.a. (survivor lists are for multiplier 3) | n.a. | E3 (literal form fails on 6688/8798 bed cycles, first: 3x+23, m=7, K=2, stop h=2) | affine |
| K03c | a cycle minimum m > 1 lies in the mod-1024 survivor list, 3 does not divide m (cycle_min_residue) | holds [L] | FAILS literally: 19, 23 stop at h=5, exactly at the transferred cutoff |d|P_5/(2^5-3^3) = 19, 23 [C] | holds (d < 0: no cutoff) [C] | FAILS literally: 13, 17 stop at h=7, exactly at the cutoff P_7/(2^7-5^3) = 13, 17 [C] | FAILS: 23 (23 mod 1024 not a survivor), 31 (stop h=8) [C] | E3 (the 3x+1 cutoffs lie below the least integer > 1 of each dropping class) | 3x+1 |
| K04 | failing starts have positive lower density in every class A mod B | holds [L, Mazur input] | holds (proxy, B <= 24) [C] | holds (proxy) [C] | holds (proxy; bad = cycles 13, 17 + escaped) [Ch] | holds (proxy) [C] | none | map |
| K05 | zero-one law for failing starts in one class | holds [L] | holds (proxy) [C] | holds (proxy) [C] | holds (proxy) [Ch] | holds (proxy) [C] | none | map |
| K06 | every orbit meets 2 mod 9; every nontrivial cycle meets 20 mod 27 | holds [L] | holds (1 mod 9, 19 mod 27 transferred) [C] | every-orbit clause FAILS at the main fixed point 1 (misses 7 mod 9); cycle clause holds [C] | FAILS literally: cycle 17 misses 2 mod 9; 13, 17 miss 20 mod 27 (no form for multiplier 5) [C] | holds (2 extra cycles; weak) [C] | multiplier 3 (3-adic backward tree) | affine-3 |
| K07 | every progression contains a start of each class | holds [L] | holds (bounded clause) [C] | holds [C] | holds (proxy) [Ch] | holds (proxy) [C] | none | map |
| K08 | boundary pairs: (u, 3u), (y, 9y+2), (b, 2b+1), (x, x+1), (x, 8x+7) | holds [L] | holds (transferred) [C] | holds [C] | holds (literal pairs found) [Ch] | holds [C] | none | map |
| K09 | each extra class is early or late (H iff not D) | holds [L] | untestable (propositional; constants 2^40, 2^63) | untestable | untestable | untestable | none (logic) | map |
| K10 | predecessor weights over an antichain sum to <= 1 | holds [L] | holds [C] | holds [C] | holds [P: forward determinism] | holds [P: forward determinism] | none | map |
| K11 | predecessor weight along a divergent orbit stays >= c(x0) > 0 | holds [L] | untestable (no divergent orbit) | untestable | untestable (cycle analogue is a tautology) | untestable | none | untestable |
| K12 | generating function has the unit circle as natural boundary | holds [P] | untestable | holds [Q: Bell-Lagarias 2015 Thm 1.3] | untestable | untestable | none known | untestable |
| K13 | a nontrivial saturated set is not 2- or 3-automatic | holds [P, external] | untestable | holds [Q: same theorem] | untestable | untestable | none known | untestable |
| K14 | non-reaching iff parity word not eventually the main cycle's | holds [L] | holds (main word 100) [C] | holds [C] | holds (main word 11000) [C] | holds on the sample; no proof there (a word does not determine a point in R) [C] | A (word determines point, via K15) | affine |
| K15 | x > y sharing n parity steps differ by >= 2^n | holds [L] | holds [C] | holds [C] | holds (odd multiplier: x = y mod 2^n) [C, P] | FAILS: x=5, y=1 share 3 parity steps, differ by 4 < 8 [C] | A | affine |
| K16 | least member of an extra class: odd, 3 mod 4, not 2 mod 3 | holds [P] | holds (M = 3, 23, 123, 171, transferred) [C] | holds (M = 5, 17) [C] | FAILS: M = 5 (class of 13) and M = 17 are 1 mod 4; analogue 'M not 3 mod 5' holds [C] | holds (M = 15, 3) [C] | F3 (the descent from 1 mod 4 needs 3 < 4) | 3-vs-5 |
| K17 | a live caller b = 1 mod 9 with arms b, 9b-1 in different classes | holds [L] | holds [C] | holds [C] | holds (literal) [Ch] | holds [C] | none | map |
| K18 | a nontrivial coinvariant / stationary survival profile | holds [L] | untestable | untestable | untestable | untestable | none | untestable |
| K19 | M mod 48 in {7,15,27,31,39,43} and four failed comparisons anchored at M | holds [P] | holds (transferred, M > |d|) [C, v2] | holds [C, v2] | FAILS: M = 5, 17 (1 mod 4) [C] | FAILS: M = 3 (3 mod 48; a small M) [C] | F3 + threshold M > |d| | 3-vs-5 |
| K20 | S46 doors are the integers 2-adically near the cycles -1, -5, -17 | holds [P, identities] | holds with centres -5, -25, -85; but 3x+5 has positive integral cycles (19, 23) [C, v2] | holds (centres 1, 5, 17 are positive cycles) [C, v2] | n.a. (identities for multiplier 3) | n.a. | C15 (no positive integral cycle other than 1) | 3x+1 |
| D01 | divergent orbit: odd-step fraction eventually >= log2/log3 - eps | holds [L] | untestable | untestable | holds on 200 escaped orbits: min 0.468 >= log2/log5 = 0.431 [Ch] | untestable | none in form (threshold log2/log a) | untestable |
| D02 | at record times 2^k < 3.0000004^(odd steps) | holds [L] | untestable | untestable | not run | untestable | F1 (the constant) | untestable |
| D03 | first crossing of X within 4096 X^(21/22) steps | holds [L] | untestable | untestable | not run (escaped orbits grow geometrically) [Ch] | untestable | none | untestable |
| D04 | injective orbit in a monotone tube grows stretched-exponentially | holds [L] | untestable | untestable | untestable | untestable | none | untestable |
| D05 | a ballot start (3^(odd steps in h) >= 2^h for all h) | holds [L] | n.a. (cycles contract) | holds at cycle minima 5, 17, which are bounded: the iff needs d > 0 [C] | holds: 55 of 200 escaped starts are ballot starts up to the cap [Ch] | untestable | S (for the iff) | untestable |
| D06 | least divergent start avoids {12, 1^(r+1)2}^omega (OddBlockDescent) | holds [L] | untestable | untestable (3x+1's centre -5 is 3x-1's cycle 5, word (12)^omega) | untestable | untestable | well-order + the negative centre -5 | untestable |
| D07 | 110/101 coding restrictions on a least divergent start | holds [P] | untestable | untestable (as D06) | untestable | untestable | as D06 | untestable |
| D08 | two-block alphabets excluded through rational cycle points | holds [P + C, Lean in part] | untestable | untestable (as D06) | untestable | untestable | as D06 | untestable |
| D09 | linear Hankel rank of parity windows | holds [P] | untestable | untestable | untestable | untestable | none in form | untestable |
| D10 | z = 2 mod 3 with 8z bounded and 8z+1 unbounded (and two other pairs) | holds [L] | holds (cycle analogue) [C] | holds (cycle analogue) [C] | holds literally: z = 2 mod 3 with 8z good and 8z+1 escaping exists [Ch] | untestable (no escapes) | none | map |
| D11 | few low fourfold visitors | holds [L] | untestable | untestable | untestable | untestable | none | untestable |
| D12 | real shadow x_j = xi 3^o/2^j - S(shift^j v) | holds [P] | untestable (cycles: excess not summable) | untestable (cycles: xi = 0) | not run (identity holds in any affine world) | n.a. (not affine) | integrality visible in form | untestable |
| D13 | reciprocals of a non-repeating orbit have bounded sum | holds [L, statement from title] | untestable | untestable | untestable | untestable | none claimed | untestable |
| C01 | all cycle points > 2^27, long period | holds [L] | FAILS: 19 [C] | FAILS: 5 [C] | FAILS: 13 [C] | FAILS: 23 [C] | F1 | 3x+1 |
| C02 | odd-step fraction in [94/149, log2/log3) | holds [L] | upper end holds (sign by d) [C] | holds (3^k > 2^A side) [C] | holds: 3/7 < log2/log5 [C] | holds [C] | F1 (lower end only) | map |
| C03 | 2^k m^o <= (3m+1)^o and m <= o/(3 Lambda) | holds [L] | holds (3m+5) [C] | holds sign-flipped [C] | holds (5m+1) [C] | holds (offset 5) [C] | none | map |
| C04 | no cycle point divisible by 3; meets 3 mod 4 and 20 mod 27 | holds [L] | holds [C] | holds [C] | FAILS literally: 33 on cycle 13, 108 on cycle 17; analogue '5 divides no point' holds; 3 mod 4 holds [C] | holds [C] | multiplier 3 | affine-3 |
| C05 | not a circuit | holds [L] | FAILS: 19 = 11100 [C] | FAILS: 5 = 110 [C] | FAILS: 13 = 1110000 [C] | holds (2 cycles) [C] | F2 (Steiner: D | 2^(A-k) - 1) | 3x+1 |
| C06 | >= 14 valleys (>= 92 minima given 2^71) | holds [L] | FAILS: 19 has 1 valley [C] | FAILS: 5 has 1 [C] | FAILS: 13 has 1 [C] | FAILS: 31 has 2 [C] | F2 + F1 | 3x+1 |
| C07 | word can be taken primitive, reduced, packed, frontier | holds [L] | untestable | untestable | untestable | untestable | none | untestable |
| C08 | small-alphabet words: length >= 47468 etc. | holds [L] | FAILS (short cycles) [C] | FAILS [C] | FAILS [C] | FAILS [C] | F2 / F1 | 3x+1 |
| C09 | minimum <= o^14.3 (Rhin hypothesis) | holds [L, Rhin] | holds (bound x |d|) [C] | holds [C] | not run (needs log 5 forms) | n.a. | none | affine |
| C10 | max > 4.15 min | holds [P] | FAILS: 19 (max/min 4.0) [C] | FAILS: 5 (2.0) [C] | holds (16.0, 6.35) [C] | holds [C] | E3 + F1 (Pandoro185 reading) | 3x+1 |
| C11a | no cover by strong stretches (RhinStretchExclusion) | holds [L, Rhin] | holds (threshold x |d|) [C] | holds [C] | n.a. | n.a. | E3 | affine |
| C11b | band, unconditional: unaccelerated max/min < 6 - 3e-19 forces n = 1 (no_nontrivial_cycle_band_subdyadic) | holds [L] | FAILS: 23 (ratio 5.043; odd exponents (1,2,2), D = 5: transferred root 23/5, hypothesis hden fails) [C] | FAILS: 5 (ratio 4.0; D = 2^3 - 3^2 = -1: hypothesis hd : 0 < D fails) [C] | holds (ratios >= 12) [C] | holds [C] | E3/F2 via hden (3x+5); S (3x-1) | 3x+1 |
| C11c | band under Rhin: max/min <= 6.18 forces n = 1 | holds [L, Rhin] | FAILS: 23 [C] | FAILS: 5 [C] | holds [C] | holds [C] | as C11b | 3x+1 |
| C12 | rank-polynomial profiles excluded; superpolynomial denominators | holds [L] | untestable (no real cycle meets the hypotheses) | untestable | untestable | untestable | none | untestable |
| C13a | entrance sum of a cycle is about m Lambda (Prop. 1 sandwich) | holds [P] | holds [C] | holds [C] | n.a. (not set up for log 5) | n.a. | none (F1 only as numerical input) | affine |
| C13b | class minimum lies below the cycle minimum | heuristic [Ch, planted worlds] | FAILS: 23 = 11010 is its own class minimum [C] | FAILS: 5 = 110, 17 = 11110111000 [C] | FAILS: 17 = 1100100 [C] | holds (2 cycles) [C] | none: fails in 54 of 251 cycles of 3x+d, |d| < 200; every cycle word without factor 00 (20 of 20) is its own class minimum [C] | false |
| C14 | a p-cycle forces a factor 1 - z^p in the disagreement clock | holds [P] | untestable | untestable | untestable | untestable | none claimed | untestable |
| C15 | D = 2^A - 3^k divides P(w) (denominator 1) | holds (definition of an integer cycle) [P] | coordinate: every 3x+5 cycle word has 3x+1 denominator 5 [C] | coordinate: denominator 1 for the words of 5, 17 read as 3x+1 cycles of -5, -17 [C] | own-world denominator 1 for 13, 17 (D = 3 divides P): integral positive cycles exist [C] | n.a. (points are not the rational points of their words) | F2 itself | 3x+1 |
| C16 | a circuit lives in d = D/gcd(D, 2^(A-k) - 1) | holds [P + C] | circuit 19 lives in d = 5 [C] | circuit 5 lives in d = -1 [C] | analogue: 13's circuit is integral for 5x+1 (D = 3) [C] | n.a. | F2 | 3x+1 |
| C17 | full complexity at length log2(X); m <= |d| k/(3|Lambda|) | holds [P + C] | holds [C, v2] | holds (sign) [C, v2] | n.a. | n.a. | E3 | affine |

| tier | meaning | rows | n |
|---|---|---|---|
| 3x+1 | fails in some 3x+d: sees 3x+1 (F1, F2, E3 or S) | K01, K02, K03a, K03c, K20, C01, C05, C06, C08, C10, C11b, C11c, C15, C16 | 14 |
| affine | holds in every 3x+d tested (transferred), fails or has no proof in R | K03b, K14, K15, C09, C11a, C13a, C17 | 7 |
| map | holds in every world tested, the non-affine random map R included (proxies or paper) | K04, K05, K07, K08, K09, K10, K17, D10, C02, C03 | 10 |
| affine-3 | holds in every 3x+d up to named exceptions, has no form for multiplier 5 | K06, C04 | 2 |
| untestable | no world here has a counterexample object of the required kind | K11, K12, K13, K18, D01, D02, D03, D04, D05, D06, D07, D08, D09, D11, D12, D13, C07, C12, C14 | 19 |
| 3-vs-5 | holds in every 3x+d, fails in 5x+1 (needs 3 < 4) | K16, K19 | 2 |
| false | fails as a universal statement (a heuristic clause) | C13b | 1 |
