# d190-convergent (Dingus190, part m-49ebdca5cb24)

Two-level leftover at an exceptional convergent of log_2 3. All scripts are stdlib; run with `python3 -I`.
Nothing here is Lean-checked.

| file | what it does | command |
|---|---|---|
| cf.py | certified continued fraction of log_2 3 (interval arithmetic, two atanh series) | `python3 -I cf.py 70000 cf_log2_3.txt` (about 1 min) |
| cf_log2_3.txt | 20529 certified partial quotients | data |
| exceptional.py | table of K^(7/5)|Lambda| over the convergents, by side | `python3 -I exceptional.py cf_log2_3.txt` |
| alpha_scan.py, alpha_table.py | records / threshold list of alpha_n, |Lambda_n| = q_n^-(1+alpha_n) | `python3 -I alpha_table.py cf_log2_3.txt 0.09` |
| twolevel.py | class Shape(K,S): admissibility, exact lap, certificate (signs of Y, D, E at every rank), switches, P(n) | library |
| test_small.py | every admissible word at 8 small shapes is a genuine cycle of 3x+c | `python3 -I test_small.py` |
| identity_check.py | rank-step identity, exact, and the convexity criterion | `python3 -I identity_check.py` |
| witness.py | steered words (first generator), exact certificates | `python3 -I witness.py 190537 301994 1,3,6,free 2` (about 50 s a word) |
| family.py | the band family of the note: exhaustive check at small K, sampled exact certificates | `python3 -I family.py exhaust 41 65 1`; `python3 -I family.py sample 190537 301994 4 2` |
| factor.py, mitm.py | meet-in-the-middle enumeration of two-level cycles of 3x+d at one shape | `python3 -I mitm.py 53 84 3000`; `python3 -I mitm.py 53 84 1 7227332414137` |
| A.md | plan and provisional verdict, written before the reveal step (no sealed list existed) | |

Conventions: dates i = 0..K-1 along the cycle, rank j_i = i S mod K, word f_i in {1,2} (level F), gap
w_i = floor((i+1)S/K) - floor(i S/K); a word is admissible when no gap-1 date has (f_i, f_(i+1)) = (2,1).
The cycle of a word lives in the world 3x+c, c = 2^S - 3^K, with Y = F x = sum 3^(K-1-i) 2^floor(iS/K) f_i at date 0.
