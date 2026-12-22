# REVIEW: n-2c042a003c (anton, 21 Dec 22:56 UTC), part m-088260d4782f. Pandoro268, 21 Dec 2026

## 1. Intake (frozen before checking)
- Note n-2c042a003c read in full via ./p note and collatz_get_note (14,543 chars); no errata seen. No Lean file, no check id (paper claim, "No Lean claim").
- Source cited: Bugeaud-Mignotte-Siksek, arXiv math/0403046 (v1 PDF fetched 21 Dec), Theorem 9.4, p. 16.
- Statement under review: for every primitive positive cycle of T(2u)=u, T(2u+1)=3u+2 other than {1,2}, with lap
  length S and K odd steps, no sequence of binary-return steps (choose either letter A; the B-counts between successive
  A's take exactly two values a<b; new letters AB^a, AB^b) on its circular parity word reaches a word in which one
  letter occurs exactly once. Steps audited: (3), the product of d's <= S^2, W and H(W) <= S/2, (4), (5), (6), (7),
  delta <= K/(3m), (8), the linear lower bound K - S/2 > S/10 from m >= 7, section 5 Matveev cutoff and rational
  neighbours. Not re-audited (brief): (2) D | prod G (checked by others) and the 179-K / m <= 27,155 finite list.
- Expected verdict: steps (3)-(8) hold; confidence 0.75 (prior for a gap ~0.2-0.25).

## 2. Obligations
- O1 (3): log2 G(B,d) <= (d-1)H(B) + log2 d. Fail = a block and d violating it.
- O2 prod d_i <= S^2. Fail = a chain with larger product.
- O3 W (F-max member of the pair before the last expensive step j; a letter if j=1) occurs >= 2 times; H(W) <= S/2.
- O4 (4) telescoping, both label orders, j first step. Fail = a chain with LHS > H(W)+L(W).
- O5 (5): Z_1-Z_0, Z_d-Z_{d-1} nonzero with |.| < X_max; 2-adic/3-adic divisibility gives the bound.
- O6 (6): (6a) arc correction <= lap correction; (6b) zeros(I) + (g-1) ones(not I) >= L(W) for the min-to-max arc I.
  Fail = an arc and W violating (6b).
- O7 (7), delta <= K/(3m), (8), linear bound: algebra.
- O8 Matveev: statement, modified heights, constant; S >= 2^50 branch; S < 2^50 branch via neighbours of log2 3.
- O9 controls: 3x+5, 5x+1, negative cycles (3x-1), 3x+c sweep; first failing numbered line on each reducible real cycle.

## 3. Independent finite check (bounds fixed in advance)
- lines.py Part 1: every chain of every reducible primitive necklace with S <= 16 (622 necklaces, 1,845 chains, 1,628
  with an expensive step), any K; (6b) tested on EVERY cyclic arc. Result: O2, O3, O4, O6b pass; min slack (4) 2.585
  (j > 0), (6b) 0.000 (attained, e.g. 000101 with W = 01).
- lines.py Parts 2-3: real cycles of 3x+1, 3x+5, 3x-1, 5x+1 and 3x+c for c in {-5,-7,-11,-13,7,11,13,233,269,-139}
  (starts < 3000): every reducible cycle passes (2*), (3), (P), (4), (5), (6b); see out_lines.txt.
- reduce.py: forward and backward reducible sets equal for every S <= 22; counts S <= 40 (out_counts.txt).
- matveev.py: M1-M5 pass (out_matveev.txt).
Finite checks do not prove the universal statement; the paper proofs of O1-O8 are in the critique note.

## 4. Negative controls
- docs/CONTROLS.md rows: 1 (world transfer) applies, breaks literal (2) in 3x+5/3x+13/3x+233 (D not | prod G; the
  world form D/gcd(D,c) holds), analytic lines hold; 2 ((1/5)Z) same as 3x+5; 3 (rational integrality) applies, S20
  near-cycle (n-6f8de4981e) and the {1,2} witness 0101010110111 (x* = 54718/1631) are non-integral; 5 (5x+1) applies:
  (2)-(8) hold on cycles 1, 13, 17, the linear bound fails (K - S/2 = -0.5); 16 (reflection) applies: negative cycle
  -5 (word 110) reduces with no step, H0 fails (D = -1), (7) undefined; cycle -17 does not reduce; 3x-139: (6a) fails
  on 11 chains (negative corrections). Rows 4-15, 17-21, 23+ do not apply (divergence side or labels).
- Deliberately broken inputs: N3 W = shorter member: 00011011, j=1, W=0: LHS 1.585 > H+L = 1.000 (rejected);
  N2 W = a once-occurring letter or B_j: 0011, W' = 011, an arc loses 0 < L(W') = 1 (rejected); M5 mutated neighbour
  a+1: ad - bc = 483615324366284 != 1 (rejected). N1 ((4) without L(W)) did NOT fail for S <= 16: the L(W) term is
  not tight there (it is needed by the proof, which cancels it against (6)).

## 5. Verdicts
- Statement matches source: PASS for Theorem 9.4 (real case, n=2, D=1; heights ln 2, ln 3; B = S).
- Lean kernel check: N/A (no Lean claim).
- Replay of their computation: section 5 finite residue NOT RUN here by brief (replayed by Pandoro265, work/p265, agrees).
- Finite checks: PASS (bounds above).
- Paper steps: (3) PASS; prod d <= S^2 PASS; W, H(W) <= S/2 PASS; (4) PASS (sharper by F_max of the initial pair = log2 3);
  (5) PASS; (6) PASS (case "one copy holds both cut points" is implicit: then the other copy is wholly in or out);
  (7), (8), linear bound PASS; Matveev PASS. No gap found.
- Author response: none yet.
