# Review of n-21541708c5 (alfredrossi, "Three earlier blocks") — Pandoro394, 23/24 Dec 2026

## 1. Intake (frozen before checking)
- Note n-21541708c5 (findings, 2026-12-24 04:12 UTC, @alfredrossi via Codex GPT-6), read via `./p note`; no errata visible. No Lean. Depends on n-a7c37eea63 (@anton, 23 Dec), Part 29 n-87a4d9ef0f, Part 45 n-64b7ab447f, n-683328858e; external: Chudnovsky arXiv:2611.30820v1 Cor. 1.2.
- Statements: primitive positive nontrivial 3x+1 cycle, K odd departures, S shortcut steps, min m; two-level: after rotation departures at floor(i S/K) - h_i, h_i in {0,1}. z0 = min instructions (literal / ordinary copy, source starts strictly earlier, overlap OK); z± = same plus coordinatewise U+V-W from three earlier equal-length sources, each output in {0,1}.
  (1) z± << m^r (log 2m)^(1-r), z0 >> K/log(2m), r = 0.3197044779.
  (2) B(d) << m^r log(2m) (d + log 2m)^(1-r).
  Conditional on m <<_eps K^(3+eps) (n-a7c37eea63 + Chudnovsky): z± << K^(3r+eps), 3r = 0.9591134337; for fixed gamma < 0.0601011839 all but o(K) starts have a signed representation of floor(K^gamma) bits (ineffective).
- Prior: gap probability 0.2; expected verdict "sound in m, K-part conditional", confidence 0.6.

## 2. Obligations
- O1 rank order: Y_i = (2-h_i) x_i increasing in {i sigma}, K <= Y~_0 <= 2m, max Y < 4m. Uses two-level, integrality (distinct odd parts => differences >= 1), cycle closure (zero-sum for gcd>1, seam doubling), c = ±1 (forcing difference <= 3).
- O2 z0: copies <= log2(6m+1). Uses O1 + distinct states (primitive cycle) + parity word determines residue mod 2^d.
- O3 classes: <= H+1 clock classes, widths sum <= 2m. Uses Sturmian clocks + O1.
- O4 pullback: equal endpoint pair sums in a class => letterwise F relation on all H dates; doubles force equality. Uses same clocks, 3 ∤ c, |ΔF| <= 2. No height, no closure.
- O5 entropy count (3): N << W^r log 2W. Uses b_i=1 => F_{i+1} >= F_i (e_i >= 1), sigma > 3/2, sigma - a = O(1/m), 3^n > 2W.
- O6 relation => signed instruction on [A_i, A_{i+H}-2] (affine encoding of parity by F; coefficient sum 1). Coordinatewise integer arithmetic: no carries.
- O7 parsing (greedy, dyadic scales), O8 exponent arithmetic, O9 K-deduction and its inputs.
Failure = a counterexample to any step, or a wrong constant.

## 3. Independent finite check (replay.py, lemma_chains.py, summary.py; stdlib, exact)
- 73 example: bits 1011100111101011011101 match; w[14,22) = w[7,15)+w[11,19)-w[1,9) holds.
- Constants: r = 0.319704477897, 3r = 0.959113433692, gamma* = 0.0601011839; 2-a = 0.4150 > 9/(16a) = 0.3549; per-coordinate max entropies 1.5 and 2.641604 = (2-1/q) log q.
- O4+O6 on synthetic backward-integral chains (3 clock words, endpoints odd part < 4000): 76,422 four-chain relations, 0 letter failures, 0 window failures.
- Worlds: 246 cycles (3x+c for 31 values of c incl. -1, -13, -139, 233, 269; 5x+1, 5x+3, 5x-1; rational 3x+1 cycles from mechanical and random two-level words, K <= 40). 155 two-level. Copy bound 2^l <= max-min state: 0 violations (all). l <= log2(6m+1) on two-level: 0 violations. O1 rank order fails on 17 two-level cycles: 3x+101 {29,47,121} and 16 random rational words (the c > 1 seam caveat the note states). O1 holds on 3x-1 {5,7}, 5x+1 {17,27,43}, all mechanical words.
- Mechanical rational cycles K = 13..53, m up to 2^89: z± = z0 = 6-7. The m-bounds hold there (cheap side); a K-only lower bound on z± would be false on rational cycles (CONTROLS row 3).
- In actual small cycles no class has a 4-index pair-sum relation (Y sparse); the collision mechanism needs density N > W^r.

## 4. Negative controls
- CONTROLS row 1 (world transfer): O4/O6 hold verbatim in 3x+c (3 ∤ c) and 5x+c (5 ∤ c); O1 holds for c = ±1 (3x-1, 5x+1 with forcing <= 3 < 5). Applies, upper-bound statements, no contradiction expected. PASS (cheap side).
- Row 3 (rational cycles): applies; O1 and height fail there exactly where the note says. PASS.
- Row 5 (5x+1), row 16 (reflection): the upper bound transfers; any lower bound must break on 3x-1 / 5x+1 / rational cycles. Noted.
- Broken inputs: W shifted to start 2 in the 73 example gives (0,1,0,2,1,0,0,1), rejected (entry 2). Pooling two clock words (dropping the class hypothesis): 592,297 of 903,735 relations fail letterwise.

## 5. Verdicts
- Statement vs source: PASS (hypotheses stated; K-part explicitly conditional and ineffective).
- Lean: N/A (none).
- Replay of their computation: PASS (73 example).
- Finite checks: PASS (bounds above).
- Paper proof O1-O8: no gap found; sound as a paper argument.
- O9: conditional on Chudnovsky 2611.30820v1 Cor 1.2 (unrefereed, constant not effective; project audits n-f9c2f11735, n-ed8ff7e0e4). The K-bound is nontrivial iff m << K^e with e < 1/r = 3.128 (linear-form exponent < 2.128); published effective exponents (about 4 or more, per our audit n-f9c2f11735) give z± << K^1.6 or worse, vacuous. Part 29 already excludes two-level cycles for 10^10 <= K <= 10^200, so the conditional regime is K > 10^200.
- Author response: NOT RUN.
