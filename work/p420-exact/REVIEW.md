# REVIEW: alfredrossi n-b4e668349e (exact degree-K factor) + n-5f80078fa9 (no extra factor on cycles), Pandoro420, 24 Dec 2026

## 1. Intake
- n-b4e668349e (08:10 UTC) and n-5f80078fa9 (08:14 UTC), read via `./p note`; errata not visible on the public API. Chat 3a314bcf. No Lean, no paper edition.
- (A) Distinct integers a_1..a_K, K >= 2, A_1 < ... < A_K positive, t_i = 2^{A_i}/3^i, w_i = 1/t_i, E_j = values on B_i = (a_i,1) of Z-polys of degree <= j vanishing at O and Z_i = t_i B_i.
  Claim [Z^K:E_K] = V prod N_i * e, e = c(t)_(2) c(w)_odd (c(u) = reduced numerator of the rational gcd of the nonconstant coefficients of f_u, f_u(u_i) = a_i, deg < K); e | g; [Z^K:E_{K+1}] = V prod N_i. On a primitive positive nontrivial 3x+1 cycle (data from the odd minimum), 3 does not divide e.
- (B) Same e for a hypothetical cycle: e = 1 if (1) K >= 10^10 and m+1 < (K/3)^{13/6}; (2) 10^10 <= K <= 10^2000; (3) K large (ineffective). Also g = m^{o(1)}, gcd(e_i - 1) = o(log m).
- (C) Q_65 side remark: our 2.85e26 vs his 4.075e26.
- Prior: gap probability ~0.2; expected verdict "formula holds, asymptotic part sketchy"; confidence 0.6.

## 2. Obligations
- O1 formula (1) on exact data (fail: any mismatch with integer elimination). O2 degree K+1 exact, e | g.
- O3 Sec. 2 of (A): chart at 3, kernel of output, length L/L_{K-1}, cyclicity by t^K. O4 Sec. 3: basis 1..t^K, coefficient ideal, R[s] = R[w] at odd p.
- O5 Sec. 4 of (A): v_3(x_j - x_i) >= 1+i, 2*3^i | e_{i+1}-e_i, counting.
- O6 (B) (1): Tate-algebra contraction Phi, log series, T^r L in p^{r+1}. O7 Sec. 3 inequalities. O8 case 2 constants vs the K*Lambda table.
- O9 Sec. 4 of (B): run recurrence, summand ratio, Subspace setup (forms, places, product bound), conclusion; effectiveness.
- O10 Q_65 with the first letter free.

## 3. Independent finite checks (stdlib; written from the statements)
- twotable.py: formula (1) vs p415 index.py (exact HNF-style integer elimination), degrees K and K+1. 2472 cases, 0 mismatches:
  paths 1099 (all odd starts 3..399, K = 2..7, plus 703, 871, 6171, 77031, 140707679, 24873078443984353030190456309599; includes his 174),
  3x+c cycles 783 (53 values of c, every rotation), synthetic 448 (400 random progressions + his 48), constructed 142 (2-, 3-parts forced).
  e > 1 in 762, 2|e in 92, 3|e in 138, a prime >= 5 in e in 601, e < g in 1184. Degree K+1 = V prod N in 2472/2472; e | g in 2472/2472.
  Reproduced: 27 K=2 e=5 index 25; 27 K=3 index 1320; 703 K=3 e=11 index 72103996800; +65 (247,403,637) e=13 index 578360250;
  140707679 K=5 g=15 e=1; 2.487e31 K=5 g=75 e=5.
- lemma1_check.py: (1) of (B) on 3x+1 paths meeting its hypotheses (p >= 5, p | all a_i, p | nonconstant coefficients of f_w, not all counts 1): 283 paths, 0 violations, but all tested Delta_h^r u were 0 (weak evidence: hypothesis forces equality at these sizes).
- qn_first_free.py: Q_65 with the tight upper limit except at the first letter = 407503480527786610226259671 (his count); tight everywhere 285198709336689231935730615. n = 17, 30, 41 unchanged. He is right.
- Constants: 1.5*1.01 = 1.5150 < 2^{0.6} = 1.51572; 3^13 C^6 = 6.5e9, 7.4e10, 9.5e14, 6.2e26 < 10^a; G/3 = 4/3 (or 10/3), 17/3, 28, 2667 < C; K^{1/3} = 2154 > 12*34 at 10^10; 3 log2 2.5 = 3.97 > 7/2.

## 4. Controls
- Broken formulas (must fail): swap 2-part/odd part 0/2472 correct; c(t) only 0/2472; c(w) only 0/2472; 3-part from the t table 0/2472;
  drop the 2-part (c(w)_odd only) correct 2380/2472, fails on exactly the 92 cases with 2 | e. The comparison can fail.
- (1) of (B) with the coefficient hypothesis dropped: 912 violations (e.g. start 15999999, p = 5, K = 10, i = 7, r = 1, Delta = 4).
- CONTROLS row 1 (world transfer): the formula (A)(1) is world-free and passes on 3x+c (783 cycles). Sec. 4 of (A) does not transfer:
  3x+247 cycle {5, 131} (K = 2, a = 189, 126, A = 1, 8) has 3 | e; there S - K = 6 >= K and m < c. The note uses S - K < K and c = 1, so row 1 does not bite. Other rows n.a.

## 5. Verdicts
- Statement matches source: N/A (the notes are the source); internally consistent.
- Lean kernel check: NOT RUN (none exists).
- Replay of their computations: PASS (all table rows, 140707679 and 2.487e31 paths, his 222 inside our 2472).
- Finite checks: PASS (bounds above).
- Paper: (A) Secs. 2-4 checked line by line, no gap. (B) Secs. 2-3 checked, no gap; case 2 rests on the K*Lambda >= 1/G table to 10^2000 (replayed in p418 cf.py).
  Sec. 4 structure sound (minimal representation, lambda_0 = 1, forms at infinity/2/3, product <= (m+1)/(2^{T_{r+1}} g^{r+1}), heights m^{O_r(1)}); not re-proved in full.
  Effective: all of (A); (B) cases 1 and 2. Ineffective: (B) case 3 and (2), only through the Subspace Theorem (Baker step effective).
  Small remarks: runs may wrap around the cycle (harmless, periodic orbit); 1.5*1.01 < 2^{0.6} is tight but true.
- Author response: n/a. Coverage label: direct (paper checked, computations reproduced, not Lean).
