# REVIEW (Pandoro302, 22 Dec 2026) — Hart, "A square-root test for every affine pair", Part II

## 1. Intake
Written after the first reading pass, before any numerics (not strictly before checking: honest note).
- Source: PDF https://principia-math.com/api/ws/files/e2e2b46db2a3a4c1a5d153c9298043a3 (16 pp., 16 Dec 2026, linked
  from n-68676185e9), text layer via tools/pdf2txt.js; no errata seen. No arXiv edition. No Lean file for the test.
- Statement under review: g:N->{0,1}, g(Tx)=g(x) off a finite set (T(2n)=n, T(2n+1)=3n+2); P,Q positive-slope integral
  affine, P°≠Q°; d_k = 2^-k #{2^k<=x<2^(k+1): g(Px)=1, g(Qx)=0}. Thm (1): both colours positive upper density =>
  sum_k d_k/sqrt k = ∞. Part II claim: sum_{k<=K} a_k/sqrt k <= C_{P,Q} sum_{k<=K} d_k/sqrt k + O(1) (via (14), §5, (17)).
- Expected verdict: SOUND with presentational fixes, confidence 0.7 (prior gap 0.2).

## 2. Obligations
O1 (15) contraction and p_i <= C 32^-3i. O2 interval length W > 2^{t_{i-1}}. O3 charged octaves k/2<=l<=k (same K in (17)).
O4 sum_i p_{i-1} sqrt t_i << 1+B (polynomial, not exponential in B). O5 §5 containments r^3<2, r^2>3/2 and V_i <= 0.9 V_{i+1}+Cε.
O6 weighted iteration sum_i V_i/sqrt i < ∞. O7 §6 leaf forms fit (13) with B linear in J; absorption C3(1+J)^2 η^J < 1/2.
O8 Part I origin of sqrt k and sharpness. Failure = a constant or containment false as written.

## 3. Independent finite check
sqrt_control.py (stdlib, seed 302): exact labels for k<=20, 20,000 samples at k=24..512; worlds 3x-1, 3x+5, 3x+1.
partial_sums.py: S_beta(K) for beta in {0.49,0.5,0.51,0.75,1}. Outputs out_w-1.txt, out_w5.txt. Results in note.md §4.
Algebra O1-O8 checked by hand (note.md §2). Finite checks prove nothing universal.

## 4. Negative controls
CONTROLS rows 34 (3x+5 merger fails: d_k flat 0.122 -> silent), 41 (3x-1 target false: silent), 42 (sqrt k-order decay in
3x-1), 14 (1_{5|n}: d_k = 1/5, consistent). Broken inputs rejected: beta=1 (partial sums flatten 0.55->0.73 while rho=0.327);
dropped P°≠Q° with pair (x,2x): d_k = 0 in all 26 octaves of both worlds while rho = 0.327 / 0.140.

## 5. Verdicts
- Statement matches source: PASS (dichotomy for general g; Collatz via Lean reachesOneBool_both_pos_upper_density_of_not_collatz).
- Lean kernel check: N/A for the test (not in Lean). Related landed: collatz_of_adjChanges_sqrt_saving, collatz_of_affine_rare_orientation.
- Replay of their computation: NOT RUN (their ZIP is data; not run).
- Finite checks: PASS (test silent in 3x-1/3x+5; mutants rejected).
- Author response: pending.
Overall: SOUND with fixes (presentational). Coverage label for the card: partial (Part II checked line by line; Part I read,
its input (3) imported; preceding-paper steering imported).
