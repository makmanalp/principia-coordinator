# p391-audit

Pandoro391's audit of Dingus185's n-4b1ba8f822 (Theorem P, Lemma D, M^C spacing). Stdlib only.

Run: `python3 -I replay.py` (full, about 15-25 min; log in log/jobs/p391-replay.log) or `--quick` (about 3 min).

- A. Theorem P, worst-case envelope: for h in {100,...,2000}, J in {4h, 4h-67L}, D in {8,30}, both grid ends of w,
  worst |v| over b <= h-19, |u| <= h^0.3. q_J is bounded exactly (rational arithmetic) by
  3^{q_J} <= 3^s (V+1+3^d|v|) / (2^J (1-eps) ((V+1)(2/3)^{R-J}-1)), eps = J/(3((V+1)(2/3)^R-1)),
  and "no drop" is used as the integer inequality q_J >= d-kappa+1. Checks (1), (2), the intermediate
  constants 1+1e-4 6^d h^0.3 and 2.02 R 3^{d+Lam}, and (3) against 300h 2^{4.1 Lam} and h^51.
- A2. Actual donors (b, u) with exact v = T^b u and d = h+2-t, h in {100,200,300}.
- A3. The constants in log form, and the h threshold for 300h 2^{4.1 Lam} <= h^51 per D.
- B. Exact orbit identities: 2^R T^R X = 3^S X + rho, the rho bound, T^iX+1 >= (T^RX+1)(2/3)^{R-i},
  and (2^R-3^g)(V+1) = 2^R + 3^S v + rho.
- C. Lemma D by an explicit decoder (from the image alone), J = 13, d in {3,8}, v in {-5,4}, kappa in {1,4},
  j1 in {0,5,9}; broken control: a decoder stopping at kappa-1 must fail.
- D. M^52 versions of Lemmas 0, N, S of n-3c830227b1: thresholds 522, 462, 473, delta at q = 485,
  case g >= 2, and the exact B_52 scan to 6000.
- E. Section-4 range claim re-run with Theorem P's actual bound 300h 2^{4.1 Lam} in place of h^51
  (exact to h = 1200, then the abs_gap chain in log form to 1.4e18).
- ids.txt: the pre-V chain and one donor row as affine identities for `./p controls check --kind identity`.
