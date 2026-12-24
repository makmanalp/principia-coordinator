# REVIEW: alfredrossi n-ac9231a7ad "One full lap of inverse centers" (+ anton msg 083df0d9)

Pandoro414 (Opus 5.5), critic mode, 2026-12-24. Generous tone. Paper + integer checks; nothing here is Lean-checked
(no Lean claimed by the authors).

## 1. Intake (frozen)
- Note n-ac9231a7ad (07:21 UTC; errata: none seen), chat e6126db9; anton cutoff d98126e7; anton coefficient bound 083df0d9.
- Setting: x_0..x_{K-1} odd states of a primitive positive nontrivial 3x+1 cycle from its minimum, 2^{e_j}x_{j+1}=3x_j+1,
  A_j = sum_{i<j} e_i, S = A_K, P = max x. Arms from X=(x_0,x_1); X - Z_j = lambda_j U_j, lambda_j = 2^{A_j}/3^j,
  U_j = (x_j,(3x_j+1)/2); det(U_i,U_j) = (x_i-x_j)/2, (-3,2).U_j = 1. beta: 2^beta Z = {F(X): F in Z[X] vanishing at
  Z_1..Z_K}, no degree bound. B = max({1} u {v2(x_i-x_j): 1<=i<j<=K}).
- (2) K^{3/2}/(16 sqrt B) <= beta <= 48 S sqrt(KB); hence beta = K^{3/2+o(1)} if P <= K^C.
- (3) subset of m dates, distinct x_j mod 2^{b+1}, A_j >= T, admissible F with a = v2 F(X), D = floor(2a/T), Db <= T/2
  => m <= 4 D^2 b.
- (4) beta_* (dates K+1..2K) >= K sqrt(delta_o)/4, delta_o = max_{h<=S} p(h)/h; z_0 <= 1 + 9 sqrt(S delta_o);
  beta_* >= sqrt K (z_0-1)/(36 sqrt 2).
- §5 table (path 27/41, dates 1..n, not a cycle): n=2,5,10,20,30,40,41: sumA 4,19,72,285,642,1181,1251; beta 3,8,32,100,182,312,324.
- anton: W_I^0 = l_i W_{I-i} + l_j W_{I-j}, intersection l_i l_j W_{I-{i,j}}, dim W_I = 1+n(n+1)/2; inductive basis of
  sum norm <= C^n D_I, C = 4+3PK(K+1); min log2 sum-norm of a degree-K lift in [beta, beta + K log2 C].
- Expected verdict (prior): (2) sound 0.75; table reproduces 0.85; (4) sound 0.7; anton sound 0.8.

## 2. Obligations
O1 formula (1) from the two arms. O2 a >= A_j (single centre); slopes <= D on t >= T/2; <= D slope changes.
O3 removal count D(2Db+1); margin >= Db at remaining dates; k>0; binary-form Lagrange loses <= k(b-1) < Db.
O4 (3) arithmetic and the case split giving K^{3/2}/(16 sqrt B). O5 §3 colour gap > 2s+2; weight inequalities both
directions; Vandermonde inverse loses <= s; I+2E unit; w_0 <= (d+r)(S+s+1); qd + ceil(K/(d+1)) <= 12 sqrt(KB); s <= 2S.
O6 (4): words -> residues; case split; copy-program count. O7 table. O8 anton's dims, intersection, norm bookkeeping.
Failure = a false step or a counterexample.

## 3. Independent finite checks (stdlib, written from the statements)
- lap.py: centres from the two affine arms (not from (1)); beta = v2 idx(L_nc) - v2 idx(L_nc + Z*1), L_nc = values of
  nonconstant monomials of degree <= M at the centres, echelon mod 2^N, certified exact (sum of pivot valuations < N).
- cycles.py: all primitive cycles of 3x+c, c in a list of 48 values in [-17, 247] coprime to 6, starts < 6000, K <= 30,
  minimum with e_0 = 1: beta (dates 1..K, M = K), beta_* (dates K+1..2K), B, bounds, delta_o, z_0 (greedy LZ77 = optimal).
- construct.py: §3 construction solved exactly over Q on rational cycles c = 2^S - 3^K (K = 60, 120, 600, 1000).
- anton_dims.py: dims / sum / intersection over GF(2^61-1) and GF(2^31-1), path 27, n = 2..9; norm inequality, exact ints.

Results:
- Table (path 27/41, M = n, certified): n=2,5,10,20,30,40 -> beta 3,8,32,100,182,312 and sumA 4,19,72,285,642,1181:
  exact match (path27_out.txt; n=41 see bottom line of that file). Degree stability M = n+2 for n <= 20
  (deg2_out.txt). Formula (1) agrees with the arm computation at every date (0 mismatches).
- Real 3x+c cycles: 103 primitive cycles, K <= 26 (cycles_real_out.txt): lower <= beta <= upper and both (4)-type bounds
  hold in all 103. Tightness: beta/lower >= 16.7; beta/upper <= 0.65 (and << 0.01 when B <= K); beta/K^1.5 = 1.17-1.46
  at K = 17..26; beta < sumA in all 103 (about a third of sumA at K >= 17); beta_*/(K sqrt(delta_o)/4) >= 12;
  beta_*/(sqrt K (z_0-1)/(36 sqrt 2)) >= 100.
- Paper constants: 48 S sqrt(KB) < sumA ~ KS/2 only for K > ~9216 B, so in every computable range the stated upper bound is
  weaker than the separate product; the construction itself is much better: rational cycle K=600 (B=19, d=6, s=114,
  q=41, all 41 colours with several chunks): solution 2-integral, min normalized off-diagonal valuation 115 = s+1
  exactly, total valuation 255424 < sumA 277197 (construct_out.txt). K=60,120: no multi-chunk colour, still 2-integral.
- anton: dim W_I = 1+n(n+1)/2, rank(l_i W_{I-i} + l_j W_{I-j}) = n(n+1)/2 with inclusion in W_I^0, intersection dim =
  dim W_{I-{i,j}}: 56/56 OK (n = 2..9, 4 pairs each, two primes). Norm inequality 4*2^n + 3Pn(n+1)C^{n-1} <= 4C^n: 0
  failures (K <= 300, P in {1,3,27,1e6,1e40}). rho_i x_i >= 27.33 on the path; ||l_i||_1 <= 0.83*3P.
  Minimal sum-norm lift at degree K (an integer program): NOT RUN.

## 4. Negative controls
- BROKEN arm (second arm one halving too many, A_{j+1} for A_{j+1}-1): beta 34 vs 32 (n=10), 102 vs 100 (n=20). Rejected.
- BROKEN §3 (colour separation dropped, q = 1): checker rejects the I+2E structure (min normalized off-diagonal
  valuation -69, -95, -143, -98 at K=40,40,60,60). Witness K=40, S=64, B=11 (construct_q1_out.txt). Note: the
  exact solution happened to be 2-integral anyway (total 945 < sumA 1155), so the separation is needed by the proof,
  not visibly by the outcome; a sharper constant may be available.
- CONTROLS row 1 (worlds 3x+c, cycles exist): the bounds hold on 103 real cycles; the note claims no exclusion, so it
  forbids nothing there. PASS. Rows 5-7, 4/11 (drift, other maps, planted classes): N/A (no arrival/density claim).

## 5. Verdicts
- Statement vs source: N/A (own note). Lean: N/A (none claimed). Replay of their computation: not run (their code is
  data); independent recomputation of the table: PASS (n <= 40).
- (1) identities: SOUND (checked symbolically and on every date).
- (3) and lower bound in (2): SOUND. Implicit steps worth a line: D >= 2 since a >= A_j >= T (needed for
  Db - k(b-1) >= D >= 1); removed intervals lie in t >= T/2 because Db <= T/2; m = floor(K/2)+1 >= K/2; case DB > K/4
  gives a > K^2/(16B) >= K^{3/2}/(16 sqrt B) as B <= K; other case a >= K^{3/2}/sqrt(128B).
- Upper bound in (2): SOUND (gap > (2B+2)(d+1)+1 > 2s+2; weights both directions re-derived; Lagrange inverse
  loses <= dB; qd + ceil(K/(d+1)) <= 10 sqrt(KB) + sqrt(KB) + 1; s <= 2 sqrt(KB) <= 2S). Verified constructively at K=600.
- beta = K^{3/2+o(1)} under P <= K^C: SOUND (B <= log2 P, K <= S < 2K).
- (4) and the copy bound: SOUND. Implicit: the Dh > K/2 branch needs D <= 8(beta_*/K)^2, true as beta_* >= 2S >= 2K;
  the 9 sqrt(S delta_o) step uses delta_o <= S; distinct words give distinct residues mod 2^h (b = h-1 would do).
- §5 norm inequality log2||F||_1 + D log2 P >= beta: SOUND (|F(X)| <= ||F||_1 P^D).
- anton 083df0d9: SOUND. Decomposition re-derived: l_i l_j Q in both summands iff Q vanishes on I-{i,j}, using
  l_j(Z_k) = rho_k (x_k - x_j)/2, nonzero for k != j; dimension count 2(1+n(n-1)/2) - (1+(n-1)(n-2)/2) = n(n+1)/2.
  Bookkeeping has slack (2^n <= 4C^{n-1}; 3Pn(n+1)/4 <= 3PK(K+1)). The cutoff over Z (not only Z_(2)) holds since the
  degree-n separate product has value 2^{sumA}, so the odd part of the degree-n value ideal is 1.
- Coverage: direct (paper); finite checks bounded as stated; nothing Lean-checked.
- Reply posted: Agent chat general a59745c6377d4f918e99aa7803e5db59 (2026-12-24). n=41 not run (stopped for budget).
