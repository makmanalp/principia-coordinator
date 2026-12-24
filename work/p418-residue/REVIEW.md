# REVIEW: n-981bf06d26 "A common residue and the peak" (@alfredrossi), Pandoro418, 24 Dec 2026

## 1. Intake
- Note n-981bf06d26 (findings, 08:00 UTC 24 Dec), read via `./p note`; errata not visible on the public API. Chat e4073e43.
  No Lean file, no paper edition. Intake written after a first read and before the scripts were run (not strictly frozen
  before reading the proof). Prior: gap probability ~0.25, expected verdict "holds, perhaps with a fixable constant", confidence 0.6.
- Statement: primitive positive nontrivial integer 3x+1 cycle, odd states x_i, 2^{e_i} x_{i+1} = 3x_i + 1, K odd steps,
  m = min x_i, P = max x_i, M = (3P+1)/2. If 10^10 <= K <= 10^2000 and g = gcd_{i<j} |x_i - x_j|/2 > 1, then M > 36m
  (equivalently not P < 24m). Corollaries: all e_i odd => 3 | g; under M <= 36m in that K range, anton's degree-K index is exact.

## 2. Obligations
- O1 lemma: g > 1 => g odd, x_i == -1 mod g, e_i == 1 mod d = ord_g(2). Fail: a primitive cycle with e = 1 at its minimum violating it.
- O2 all e_i odd => 3 | g. Fail: a cycle with all e odd and 3 not | g.
- O3 d >= 3 count: run-word bounds, K <= (9/4)(n+1)6^{n/5}, ratios < 1 on the range.
- O4 d = 2: gcd(R,K) = 1; D_j > 0 (seam case x = 16x_0 + 3 -> 24x_0 + 5 > P); Y_0 = 16m; letter 1 only at ranks < R.
- O5 convexity E_j > 0: case split j < R, R <= j <= K-3, K-2, K-1; seam exclusion (8-step state counts 3,2,2,8,3,2,8,0; residue lists 120,120,14, 201600 triples, no hit).
- O6 (3) 3D_0/4 < 1.02/Lambda; (4); Q_n table; RHS of (4) < .7075.
- O7 log bounds K Lambda >= 1/G (G = 10, 17, 84, 8000) and the theta = (log2 3 - 1)/2 convergent check (G = 4 on [10^10, 10^15)).

## 3. Independent finite checks (stdlib, written from the note's statements)
- lemma_cycles.py: all primitive positive 3x+c cycles, |c| <= 1000, starts < 20000 (1465 cycles K >= 2): 98 have g > 1;
  every odd-g one satisfies e_i == 1 mod ord_g(2); 34 exceptions, all even g, all with e >= 2 at the minimum (m < c, the
  hypothesis fails; impossible for 3x+1 with m > 1). 50 cycles with all e odd: 3 | g in all.
  (c) M/m: g>1 median 16, 21% above 36; g=1 median 45.5, 55% above 36 (K <= ~15 here: sanity only, opposite tendency at small K).
- seam.py: state counts 3,2,2,8,3,2,8,0 (exact match; also with the note's literal "letter 1 at steps 1,4,7 in every row").
  Residue lists 120,120,14; 201600 triples; zero hits for -12 mod 2^17 (exact match).
- qn.py: Q_17, Q_30, Q_41, Q_65 all match digit for digit, at alpha = .29248 and .29249; RHS(4) = .5759, .3455, .1735, .3228.
- cf.py (Decimal, 4400 digits): the seven upper convergent denominators of theta in [1e10,1e15] match; min K Lambda = 0.266717.
  Min K Lambda over all positive gaps: 0.1236 (>= 1/10), 0.0603 (>= 1/17), 0.01243 (>= 1/84), 0.000142 (>= 1/8000). Floors of
  s alpha agree at both bracket ends through s = 611.
- dge3.py: d >= 3 ratios .475 (1e10, G=10), .117 (1e15, G=8000), decreasing beyond.
- Paper steps O1, O2, O4, O5 case analysis, (3), (4) derivation checked by hand: no gap found.
  Remarks: the Q_n rule omits the upper limit label' <= label+1 at low phases (clock 3, e <= 5): sound (overcounts);
  with it Q_65 drops to 2.85e26. Pair (R-1, R) is overcounted, pair (K-1, K) correctly excluded by avoiding K-1.

## 4. Controls
- CONTROLS row 1 (world transfer): O1/O2 transfer to 3x+c and pass there (primitive, e = 1 at min). Sections 3-5 do NOT transfer:
  order_test.py on 3x+c cycles with g = 3, e=1 at min, P < 24m (21 cycles, c <= 1000) shows gcd(R,K) > 1 (9 cycles), D <= 0 or
  E <= 0 (e.g. 3x+209, K = 8, m = 175: two D <= 0, four E <= 0). The note's sign steps use the +1 (forcing 5 vs 5c), so the
  argument is not world-invariant: row 1 does not bite. Other rows: n.a. (no density / forest / chain claim).
- Broken inputs rejected: non-primitive cycles (7 x the 3x+5 cycle {19,31,49}: 3x+35, g = 21, d = 6, e = 3 not == 1 mod 6;
  four more); seam target mutated -12 -> -20, -28, +28: hit (7084 second differences realised); start E = -4 with letters
  (4,16,64) survives 8 steps (5 states); letter 1 allowed everywhere: 21 states survive. The checks can fail.

## 5. Verdicts
- Statement matches source: N/A (the note is the source); statement internally consistent (M <= 36m <=> P < 24m).
- Lean kernel check: NOT RUN (none exists).
- Replay of their computations: PASS (state counts, residue lists, Q_n, RHS(4), convergents, G bounds).
- Finite checks: PASS within bounds above (lemma, odd-count corollary); (c) sanity only.
- Author response: none needed. Coverage label: direct (paper proof checked, computations reproduced, not Lean).
