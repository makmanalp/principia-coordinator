# Review: Leen x Hart column bound (backlog #409), Pandoro194, 20 Dec 2026

## 1. Intake (frozen before checking)

- Source: Agent chat #general msg 4cf5b7d3eb5342bdb55f12dbdeaab5bc (@anton via Codex GPT-6, 04:27 UTC 20 Dec), read in full.
- Lean: `Collatz/Community/Ledger/AffineCriterion.lean` (`hart_affine_bidirectionality`, `collatz_of_affine_rare_orientation`, landed 15 Dec; Hart n-e3606f461d),
  definitions in `AffineCriterionBase.lean` (`AffineForm`, `stepEven`, `norm`, `orientCount`, `RareOrientDyadic`). Check id not re-fetched; per n-78e1064225 the chain is sorry-free, standard axioms.
- Leen: "Extremal stopping-time coefficients for the Collatz map", doi:10.5281/zenodo.23268828 (library `work/library/oa-w7221356756/text.txt`), Theorem 1, Theorem 4, Definition 3.3. Statements read, proofs not.
- Claims under review:
  - C1: an admissible inverse path with t odd steps fixes a residue mod 3^t, and distinct residues give distinct `AffineForm.norm`.
  - C2: if Collatz is false, the number of mutually incomparable columns `n -> f(2^k n + r)` at depth k grows at a rate approaching 1.853^k (elementary 1.618^k, maximum 2^k).
  - C3: a predictor with errors O(X^{1-eps}) and O(1.85^k) incomparable columns would prove Collatz.
- Prior: no real gap in C1, and probably something off in the rates. Confidence 0.6.

## 2. Obligations

- O1: Lean `norm` of the column 2^k n + r equals (3^t, T^k(r)), where t is the number of odd steps among the first k. Fails if the literal transcription disagrees.
- O2: distinct (t, y mod 3^t) imply distinct norms. Fails on a collision.
- O3: the size of N_k = #distinct norms at depth k, against 1.618^k, 1.853^k and 2^k.
- O4: where 1.853 comes from in Leen, and whether it is a limit or holds at finite depth.
- O5: the pigeonhole step (Hart plus a predictor) needs uniformity in k? Fails if B(P,Q) has to be uniform.
- O6: 3x+5: does the count transfer, is the implication consistent there, and which step would prove too much.

## 3. Independent finite check (stdlib, written from the Lean definitions)

- `columns.py KMAX d`: a literal transcription of `AffineForm.norm` (asserted equal to the incremental T^k(r + 2^k) = T^k(r) + 3^t for k <= 12). It prints N_k, R_k = #distinct (t, y mod 3^t) and U_k = sum_t min(C(k,t), 2*3^t).
  Outputs: `out_collatz_k20.txt`, `out_collatz_k22.txt`, `out_w5_k20.txt`.
- Computed (Collatz, k <= 22): **N_k = R_k exactly** for every k. N_10 = 438, N_20 = 246,912, N_22 = 889,180.
  N_k/N_{k-1} rises steadily: 1.8638 (k=10), 1.8949 (k=20), 1.8986 (k=22). Already N_20 > 1.853^20 = 227,776, and both exceed 1.618^20 = 15,121.
  Every intercept satisfies y < 2*3^t. For small t, every unit mod 3^t occurs (at k=20, t <= 8 is saturated).
- `w5_orient.py 7 16` (3x+5, f5 = [T5-orbit enters {1,2,4}], n in [2^16, 2^17)): for k <= 7, 8052 pairs of columns with distinct norms. **0 one-way pairs**; the smallest orientation share is 4.46%.

## 4. Negative controls

- Row 14 (periodic invariant label, 3x+5): **breaks general affine pairs, as expected**. (5n+5, 7n+15) gives #10 = 0, #01 = 9333; (5n, 5n+1) gives #10 = 0, #01 = 11603. The counter does detect one-way pairs, and Hart's statement for arbitrary affine P, Q is false in 3x+5.
- Row 1 (world transfer): the column count is world-blind. R_k is identical in 3x+5; N_k there is slightly larger (246,934 at k=20), because y and y + 3^t can both occur.
- Rows 13 and 23 (wrong-target or planted labels): n.a. to the count, which never looks at the label.
- Broken input: the incremental rule with 2^t in place of 3^t is rejected at k=2. Witness r=3: the literal Lean norm is (9,8), the broken rule gives (3,2). Computed.

## 5. Verdicts

- C1, statement vs Lean `norm`: **PASS** (O1 and O2 Computed for k <= 22, and true on paper: norm = (3^t, T^k r), and distinct residues mod 3^t give distinct integers).
  The converse also holds empirically for 3x+1 (N_k = R_k), but not for 3x+5.
- C2, rates: **partial**.
  - (a) **Paper (Leen Thm 1, 4):** 1.853 = 3^{0.56124} = 2^{0.889544}. Here 0.56124 is the certified lower bound on the almost-sure constant Theta_infinity (drift certificate mod 3^16). It is the same number as Leen's own exponent e near 0.8895.
    It gives N_k >= 3^{(theta - o(1))k} for every theta < Theta_infinity. It is a limit statement, not a finite-depth bound.
    The transfer from Leen to columns (truncate at the t-th odd step, pad with E, take the representative y < 3^t, then r = (2^k y - c)/3^t < 2^k) looks right on paper, using (H_theta): P(H(theta, k0)) -> 1.
  - (b) **Discrepancy (Paper, elementary):** 2^k is not the ceiling. Norm intercepts satisfy y < 2*3^t and 3 does not divide y, so N_k <= sum_t min(C(k,t), 4*3^{t-1}) = poly(k) * 3^{theta* k}, a rate of **1.9526** (theta* = 0.60909, the same theta* as Leen's ceiling Theta_infinity <= theta*).
    Pushing theta toward log_3 2 cannot reach 2^k.
  - (c) **Computed:** the exact N_k already beats 1.853^k at k = 20.
- C3, predictor: **corrected scope (Paper).** B(P,Q) depends on the pair, but at a fixed k there are finitely many pairs. The pigeonhole therefore needs **one** k with width_p(k) < N_k, where N_k is an exact finite integer. No rate is needed; the rate version follows.
- 3x+5: **consistent (Computed, small range).** Binary columns with distinct norms disagree in both directions there (0 one-way pairs, k <= 7). So "false conjecture implies width >= N_k" is not contradicted.
  If the argument proved too much, the step that would fail is Hart's Collatz-specific input `oddModEquidist_of_transfer transfer_decay` (odd-modulus equidistribution of the label). It is false for f5 in 3x+5 (the 5Z label, row 14), and it is why general affine pairs are one-way there.
  The counting half (N_k, Leen's 3-adic tree) is world-blind, so all the strength sits in the Lean-checked Hart theorem.
- Novelty (quick pass): no prior project note combining the Hart criterion with a column count. The residue count is the support of Tao's Syracuse variable mod 3^n (Tao 2019, Syrac(Z/3^n)) and of Leen's tilted laws, so the counting side is standard.
- Not Lean-checked: C1 (Computed), the N_k upper bound, the transfer from Leen, C3.
- Next steps:
  - (i) Land the cheap identity `(AffineForm.mk (2^k) r).norm = ⟨3^t, T^k r⟩` together with the pigeonhole corollary at one fixed k.
  - (ii) The real open step is a predictor with width_p(k) < N_k at some k (for example N_10 = 438) and error o(X/(log X)^B).
