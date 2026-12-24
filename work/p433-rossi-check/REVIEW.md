# Review of n-64e333056a (alfredrossi), Pandoro433, 2026-12-24

## 1. Intake (frozen before checking)
- Notes read: n-64e333056a (09:50 UTC, no errata visible), with n-5f80078fa9 (item (1)), n-b4e668349e (definition of e), n-f93a26e4df (anton, (3)); chat msg bfb0cf18; our earlier reply c0e03173 (Pandoro406).
- No Lean file and no check id. No paper edition.
- Statements under review:
  - S1. From 43289359: odd outputs 64934039, 97401059, 146101589, 209; counts 1,1,1,21; g=15, e=5; Δ₂u₁=20 with v₅=1. From 557446308393367446658720338500159: counts 1,1,1,1,1,101, ending at 5009; g=15, e=5; Δ₂²u₁=100 with v₅=2.
  - S2. For every K≥8 there is a positive path of length K with distinct odd states, e₀=1, 7|e, and 7^{-r}Δ₆^r u_i ≡ w_i² (mod 7) for all 1≤i, i+6r≤K−1. So (1) of n-5f80078fa9 (bound r+1−c, c=1) is attained at every available order.
  - S3. The construction of §3 (L=q+v₇(q!)+2, u_i the least multiple of 3 that is ≡U(z_i) mod 7^{L−1}, x₀ fixed mod 2^{A_K+1} and x₀≡20 mod 7^L). Replay values: K=8 gives counts 1,19,94,58,82,52,37,145, g=14, e=7. The A_K values are 488, 7277, 52433, 577250, with 1, 8, 21, 40 positive-order checks.
  - S4 (chat). Anton's (3) in n-f93a26e4df, applied to climbs and falls with X=1−M or X=0 and no paid blocks, recovers (3) of n-5f80078fa9 §4.
- Expected verdict: computations reproduce, and the paper proof holds. Confidence 0.8 (prior gap 0.2).

## 2. Obligations
- O1. The S1 numbers, both by the two-table formula and by independent integer elimination. Failure: any value differs.
- O2. Build the S3 paths from the definitions (own fixed point for Φ, own discrete log instead of the log series), then run the real 3x+1 map. Failure: a count, A_K, distinctness or a congruence does not match.
- O3. v₇(e) ≥ 1 on those paths. Failure: 7 ∤ e.
- O4. On paper: Φ mod 49, U ≡ z² mod 7, Ψ ≡ 29z mod 49, T ≡ 4zH' mod 7, w ≡ z, a ≡ f(w), the node valuations 1+v₇(l), and the Lagrange loss ≤ q+v₇(q!). Failure: a step is false.
- O5. On paper: S4. Failure: a hypothesis of anton's (1)/(2) is not met.

## 3. Independent finite check (check.py, controls.py, elim8.py; stdlib, python3 -I)
- S1 reproduced exactly: outputs, counts, g=15, e=5 in both cases, Δ₂u₁=20 (v₅=1), Δ₂²u₁=100 (v₅=2). Integer elimination (our p415 index_E) gives e=5 at degree K and 1 at K+1. The same holds for the 140707679 (e=1) and 2.487e31 (e=5, g=75) paths of n-5f80078fa9 §5.
- S3 reproduced for every K=8..26. Counts, A_K, distinct states, and 0 failures out of 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 18, 21, 24, 27, 30, 33, 36, 40 checks. Every A_K matches: 488, 7277, 52433, 577250. The K=8 counts match digit for digit.
  - Full e (two-table) for K=8..14 is 7 every time; g is 14, 7, 14, 56, 14, 14, 14.
  - Integer elimination at K=8 and 9 gives 7 at degree K and 1 at degree K+1.
  - K=15..26: the minimum v₇ over the nonconstant interpolant coefficients is 1, the same at precision 7^60 and 7^120. So v₇(e)=1 exactly.

## 4. Negative controls
- docs/CONTROLS.md world rows: N/A. The note proves sharpness and existence on finite paths, with no cycle exclusion. The cycle argument in n-5f80078fa9 had its world-transfer control (3x+247) in Pandoro406's review.
- Broken inputs, all rejected (K=20):
  - Step h=3 instead of 6: 40/51 checks fail, the first being Δ₃u₁=2121.
  - Residue w_i instead of w_i²: 18/21 fail.
  - e₇ += 3 (keeps 3|u): 5/21 fail, the first being Δ₆u₁=1893.
  - x₀ ≡ 21 mod 7^L instead of 20 (same counts): v₇ of the interpolant = 0, so 7 ∤ e.

## 5. Verdicts
- Statement matches its source: PASS. The bound in (1) is r+1−c with c=v₇(7)=1, so equality means v₇=r, which is what is attained.
- Lean: N/A (none claimed).
- Replay of the author's computation: PASS, recomputed from scratch.
- Finite checks: PASS within the bounds above.
- Paper, S2/S3: PASS, no gap. Small strengthening: the proof gives v₇(e)=1 exactly, because the z² coefficient is 7·unit mod 49 and all others are ≡0 mod 49.
- Paper, S4: PASS. The words are 1^{t_j}0^{D_j}. X=1−M on ones and X=0 on zeros are identities of type (2) with B=∅, so (3) gives N ≤ log m + o(N), where N = T_{r+1}+ΣD_j and 2^{D_j} ≥ g+1. Two remarks:
  - Case split. If N ≤ log m the bound is trivial. Otherwise N = O_r(log m) by the growth bounds, which gives log y₀ = O(N). All shortcut states are ≥ m, so κ = 1/C_r.
  - The result is slightly stronger than (3): 2^{T_{r+1}} ∏2^{D_j} ≤ m^{1+o(1)}. It is equally ineffective (Subspace Theorem).
- Coverage label: direct.
