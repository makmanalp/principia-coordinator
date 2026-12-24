# Review of n-25d9732e9b ("Strict convexity at three levels near the cut"), Pandoro406 (Opus 5.5), 24 Dec 2026

Requested by @alfredrossi in Agent chat general (msg 7c42441749b3403ab699888c845402ff): "a check of the two wrap ranks
and the zero test". Earlier referees of the series: work/p397-fourranks (n-141b239d75), work/p402-overlap (n-f892b33831).

## 1. Intake (frozen after one read, before any computation)

- Note n-25d9732e9b, 2026-12-24 06:01 UTC, @alfredrossi (Codex, GPT-6). No errata visible at read time. No Lean file,
  no check id. Cited inputs: Part 33 (n-2f84355760: rank coordinates, Y_0 = 4m, D_j > 0, 2^W <= (P/m)e^Lambda,
  Lambda < 12(52 ln K/K)^0.41 on three levels), Part 29 (n-87a4d9ef0f: pair exclusion at an internal clock 1),
  four Lean klam theorems TwoLevelKLambda{,2,3,4} (n-f0e5cc12b1), n-141b239d75 + n-f892b33831 (four ranks, overlap).
- Setting. Primitive nontrivial positive integer 3x+1 cycle, K odd steps, S shortcut steps, m/M min/max over all
  shortcut states, Lambda = S ln2 - K ln3 > 0. Rank coordinates: 2^{e_i} x_{i+1} = 3x_i + 1, sigma = S/K, A_0 = 0,
  rotate so min_i (i sigma - A_i) = 0, W = max. Assume W < 3. j = iS mod K, h_j = floor(i sigma) - A_i in {0,1,2},
  F_j = 2^{2-h_j}, Y_j = F_j x_i, extended by F_{j+K} = 2F_j, Y_{j+K} = 2Y_j. D_j = Y_{j+1}-Y_j, E_j = D_{j+1}-D_j,
  Tj = (j+S) mod K, b = floor((j+S)/K) in {1,2}, C_j = F_j - 2F_{j+1} + F_{j+2}; 2^b E_{Tj} = 3E_j + C_j.
- Claim S2 (sign test). J = largest rank at height 2 (0 if none), J < K-2; exceptional ranks -2,-1,0..J mod K.
  If 3^L > max_{0<=j<K} D_j and dist(lS, KZ) > J+2 for 1 <= l <= L (condition (1)), then E_j > 0 for all j. Steps:
  (a) regular j, E_{Tj} = 0 => C_j = 0, letters equal, E_j = 0; so a zero after L regular dates forces 3^L | D;
      hence E != 0 at exceptional ranks under (1);
  (b) no jump: E_j <= -1 => E_{Tj} <= 0; off the wrap ranks letters in {1,2,4}, C <= 6, C != 5; at the two wrap
      ranks (j = K-2, K-1) letters in {2,4,8}, Y's even, b = 2, halve and repeat;
  (c) zero test: E_j = 0 (necessarily regular) => E_{Tj} <= 0 by the parity of Y/2 (odd for letter 1, twice odd for 2);
  (d) T is one cycle, sum E_j = D_0 > 0, so all E_j > 0.
- Claim S3: (2) D_0/(2K) < B, max D < 4BK with B = 0.510 + 0.351 d when K Lambda >= 1/d, K >= 10^10; counting
  inequality (3).
- Claim S4: table of six rows (a,b,d,delta,L,n,k, left > / right <) contradicts (3), giving M/m > 6.012 / 6.006 /
  6.00026 on 10^10..10^100 / ..10^310 / ..10^2000; Part 30 pair (K,S) = (205632218873398596256, 325919355854421968365)
  gives M/m > 6.06. Integer checks: 3^L > 4B 10^b; ||l log2 3|| > delta + 2/10^a + 3l/10^12 for l <= L, unperturbed
  minima at l = 12,41,53,53,306,665 (last > 0.0000629795); K Lambda lower values at convergents .123590247,
  .060304590, .012432389, .013067954, .000209427, .000142055; small end Lambda < 0.000005.
- Claim S5: for fixed gamma > 0 and M/m <= 6 + K^-gamma, K^{7/5} Lambda -> 0 and m/K^{12/5} -> infinity.
- Expected verdict: S2 sound (prior 0.8; the step was read through once while reading, so this prior is not blind),
  S4 integers reproduce up to rounding (0.8), S5 sound modulo the inherited n-f892b33831 (0.75).

## 2. Obligations

- O1 Recurrence 2^b E_{Tj} = 3E_j + C_j with the doubling extension, including at Tj in {K-2, K-1} and j in {K-2,K-1}.
  Failure: a mismatch in exact integers on any test cycle (3x+c world, where the c=1 identity becomes 3E + cC).
- O2 (a) For a regular j (letters in {2,4}^3) 3 | C_j => C_j = 0 => letters equal; zero chain => 3^L | D. Failure:
  a regular triple with 3 | C, C != 0.
- O3 (a) Exceptional ranks pairwise differ by at most J+2 mod K, so (1) forbids an exceptional rank among
  T^-1 e .. T^-L e. Failure: miscount of the interval length.
- O4 (b) No jump off the wraps: all letter triples in {1,2,4}^3 have C <= 6, C != 5, and E <= -1 with b in {1,2}
  gives E_{Tj} <= 0. Failure: one triple/E/b with E_{Tj} > 0.
- O5 (b) Wrap ranks: the triples are (F_{K-2}, F_{K-1}, 2F_0) and (F_{K-1}, 2F_0, 2F_1); F_0 = 4, F_1 = 4, and
  F_{K-2}, F_{K-1} in {2,4} by J < K-2; b = 2 there; halving gives the same test with 2E_{Tj} on the left.
  Failure: a wrap triple outside {2,4,8}^3, b = 1, or a halved triple/E with E_{Tj} > 0.
- O6 (c) Zero test: E_j = 0 at a regular rank with y = (F/2) x, x odd, gives E_{Tj} <= 0. Failure: an odd-x
  triple with E = 0 and C > 0.
- O7 (d) {E <= 0} is T-invariant; T one cycle; sum_{j<K} E_j = D_K - D_0 = D_0.
- O8 S4 integers and thresholds, recomputed from scratch (log2 3 to > 4200 digits, own continued fraction).
- O9 S4 logic: left of (3) increasing and right decreasing in K; J/K <= (eps/6 + Lambda)/ln 2 < delta per row.
- O10 S5 at the level of a paper sketch.

## 3. Independent finite check

Scripts (stdlib, exact integers unless stated): `local.py` (exhaustive local steps), `zero_all.py` (zero test without
regularity), `worlds.py` (3x+c cycles), `thresholds.py` (section 4 integers), `ctrl_caps.py` (mutated constants).
Outputs in the matching `*_out.txt`.

- O1 recurrence: exact in 1,799 actual 3x+c cycles (K = 5..40, W < 3, J < K-2) as 2^b E_T = 3E + cC at every rank,
  wrap ranks and Tj in {K-2, K-1} included: 0 mismatches. (Derivation by hand: b = floor((i+1)sigma) - floor(i sigma);
  the doubling extension makes the identity hold for all j.)
- O2: no triple in {2,4}^3 with 3 | C and C != 0. In the worlds, "regular j, E_T = 0 => E_j = 0": 0 failures.
- O3: the exceptional set is a circular interval of J+3 ranks, spread J+2 (checked on samples), so (1) is exactly
  what forbids an exceptional rank among T^-1 e .. T^-L e; with L regular predecessors and constant letters,
  2^(sum b) D_e = 3^L D_start, so D_e >= 3^L > max D. Sound.
- O4: over {1,2,4}^3, C takes values -6..6 except 5 (and -5 does occur, 5 does not); E in [-200,-1], b in {1,2}:
  0 cases with E_T > 0.
- O5 (wrap ranks). Correction of detail, not of substance: at j = K-1 the triple is (F_{K-1}, 2F_0, 2F_1) where F_1
  is the letter at RANK 1 (travel index i with iS = 1 mod K), so 2F_1 can be 2, 4 or 8, not only 8. Still in
  {2,4,8}; F_0 = 4 since rank 0 is i = 0 at height 0; F_{K-2}, F_{K-1} in {2,4} by J < K-2; b = 2 since S >= K+2.
  Over all ten wrap triples, and over all of {2,4,8}^3, with E even <= -2 and b = 2: 0 cases with E_T > 0.
  The note's halving argument is right as written. b = 2 is used: see controls.
- O6 (zero test): regular letters {2,4}^3, odd x in [1,99]^3, E = 0: 0 cases with C > 0. The parity argument
  (outer letters agree; (2,1,2) gives 0 mod 4 vs 2 mod 4) is right.
- O7: sum_{j<K} E_j = D_K - D_0 = 2D_0 - D_0 = D_0 > 0 with the extension; T = +S mod K is one K-cycle. Sound.
- (2): re-derived: 2^sigma z_{i+1} = 3z_i + 2^{-h_j-j/K}; forward from the max z_{i+1} >= e^{-Lambda/K} z_i;
  one lap gives Z(1-e^{-Lambda}) <= (1/3) sum_j (1 - j/(2K)) = (3K+1)/12; D_0/(2K) <= (3K+1)/(6K)(1 + 0.70/K + 0.70 d)
  < 0.510 + 0.351 d. Sound.
- (3): re-derived as K - (n+1)(J+3) <= (7/9)^k (BK + (n+1)3^n) (residue classes mod 3^n per clock interval; spans
  sum to D_0/2). Sound given the inherited Part 29 pair exclusion.
- O8 integers (thresholds.py; log2 3 to 4,300 digits by atanh series, interval continued fraction, 4,166 partial
  quotients, 3,902 convergents with q <= 10^2000, same count as the note):

| row | min K Lambda (mine, at q) | note | 1/d | 3^L > 4B10^b | min ||l log2 3||, l | (1) check | left (3) | right (3) |
|---|---|---|---|---|---|---|---|---|
| 10,15 | 0.123590248 (q~10^11) | .123590247 | .1 | yes | 0.0195500 at 12 | yes | 0.9430 | 0.8189 |
| 15,20 | 0.060304590 (q~10^17) | .060304590 | .0588 | yes | 0.0165375 at 41 | yes | 0.9250 | 0.6754 |
| 20,40 | 0.012432390 (q~10^22) | .012432389 | .01190 | yes | 0.0030125 at 53 | yes | 0.8770 | 0.6273 |
| 40,100 | 0.013067954 (q~10^96) | .013067954 | .01190 | yes | 0.0030125 at 53 | yes | 0.7870 | 0.0264 |
| 100,310 | 0.000209427 (q~10^272) | .000209427 | .0002 | yes | 0.0014748 at 306 | yes | 0.8246 | 0.0079 |
| 310,2000 | 0.000142055 (q~10^1407) | .000142055 | .000125 | yes | 0.0000629796 at 665 | yes | 0.9924 | 0.0126 |

  Every printed bound holds (left > printed "above", right < printed "below"), k <= floor(0.414(n-1)), n <= L,
  (eps/6 + Lambda)/ln2 < delta in each row (row 6: 0.00006252 < 0.0000628, using Lambda < 10^-9 from Part 33's
  bound, 5.6e-39 at 10^100). Small end: m >= 8.416e14 at K = 10^10, K/(3m) <= 3.96e-6 < 5e-6 (decreasing in K);
  J/K < log2(1.002) + 0.018/ln2 = 0.02885 < 0.029; Part 33 bound 0.01743 < 0.018 at 10^10; Lambda < 0.5013 K/(K-1);
  2^W < 6.621 < 8. Part 30 pair: gcd 1, K Lambda = 0.018303 > .01830, 3^47 > 4BK, min ||lS/K|| (l <= 47) = 0.01654,
  left 0.40550 > .405, right 0.39885 < .400, (0.01 + 5e-6)/ln2 = 0.014434 < .0145.
- Finding: the three caps are each pinned by condition (1) at a convergent denominator of log2 3. The largest cap
  that (1) allows is 6.01250 on 10^20..10^100 (l = 53), 6.00613 on 10^100..10^310 (l = 306), 6.00026 on
  10^310..10^2000 (l = 665, since L >= 665 there); rows from 10^10 and 10^15 would allow 6.081 / 6.069 by spacing
  and are limited by (3) instead. Next convergent denominator 15601 (L reaches it near K ~ 10^7440).

## 4. Negative controls

- `./p controls` registry kinds (identity/chain/pair/density): N/A for a sign lemma plus a counting certificate.
  CONTROLS row 1 (3x+c worlds) done by hand in worlds.py: over 1,799 cycles the recurrence holds with cC, the
  zero test and step (a) never fail (they do not use c = 1), but the no-jump step fails 2,489 times (first witness
  3x+269, K = 5, wrap rank j = 3, letters (4,4,8), E_j = -188, E_T = +128) and 15,185 ranks have E <= 0. So the c = 1
  input enters exactly at the no-jump step (C <= 6, C != 5), as the note's last paragraph says. Row 1 PASSES in
  that sense. (D <= 0 also occurs, 6,183 ranks: Part 33's D > 0 is likewise a c = 1 input.)
- Local 3x+c: with C -> cC, c = 5, 7, 11, 13, the no-jump scan gives 34/52/86/102 witnesses (e.g. c = 5, letters
  (1,1,2), E = -1, b = 1, E_T = 1).
- Wrap with b = 1 instead of 2: witness letters (4,2,8), E = -2, E_T = 1. Letters {1,2,4,8} off the wrap without
  halving: 19 witnesses, e.g. (1,1,8), E = -1, E_T = 2. So the b = 2 and evenness facts at the wraps are load-bearing.
- Zero test with x allowed even: witness letters (2,2,4), x = (2,2,1). Zero test at an EXCEPTIONAL rank (dropping the
  clock-spacing input that excludes zeros there): witnesses (2,1,4) and (4,1,2) with odd x = (1,3,1) (Y = (2,3,4),
  E = 0, C = 4, E_T = 2 or 1), and at the wrap (4,2,8) with x = (1,3,1) (E_T = 2). So condition (1) is load-bearing:
  without it a zero at an exceptional rank can turn positive and the invariance argument stops.
- Mutated constants: row 6 with cap 6.00027 needs delta 0.0000649 > ||665 log2 3|| = 0.0000629796, so (1) FAILS at
  l = 665; row 5 with L = 300: 3^300 < 4B 10^310 (rejected); row 1 with k = 8: k > floor(0.414*17) = 7 (rejected).

## 5. Verdicts

- Statement matches source: PASS (hypotheses W < 3, J < K-2, (1) explicit; table rows with K ranges and endpoints).
- Lean kernel check: N/A (no Lean; the d column cites four Lean klam theorems, which I did not open; my own
  continued-fraction check reproduces their use, K Lambda >= 1/d in every row).
- Replay of their certificate: PASS. All six K Lambda values agree to the printed 9 digits (mine rounded down
  differ by at most 1e-9 upward, consistent with their rounding down), all minima/argmins, all (3) sides, Part 30.
- Finite checks: PASS (local steps exhaustive over the stated letter sets, E in [-200,200], odd x <= 99/199;
  1,799 3x+c cycles for the formal steps).
- S2 sign test (wrap ranks, zero test, no jump, invariance): sound. One detail to fix in the text: 2F_1 at the
  K-1 wrap is the doubled letter at rank 1, so it may be 2, 4 or 8; the argument covers all three.
- S3, S4: sound given the cited inputs (Part 33: D > 0, Y_0 = 4m, the W and Lambda bounds; Part 29 pairs; klam).
- S5: plausible paper sketch, not checked line by line; it inherits n-f892b33831 (reviewed in work/p402-overlap).
- Coverage label (paper statement): direct (for S2, S4); S5 partial.
- Author response: NOT RUN.
- 2026-12-24: reply posted in Agent chat general, id 9b6906d229354236b2b2ec4770555d3e (reply_to 7c42441749b3403ab699888c845402ff).
