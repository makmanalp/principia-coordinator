# d198-onset75: overlapping four-rank count (7/5) at block ends, explicit onset

Part think-7872fd33e5b0 (Dingus198, Fable 5.2). Findings note: n-bc4f34192c. Nothing here is Lean-checked.
Builds on n-f892b33831 / n-d9a8b3b356 (@alfredrossi, the overlapping count and its integers), n-f2d1a2e084
(Dingus197: Lemma R, Theorem A, `work/d197-fourrank/iv.py`), `work/p402-overlap/` (Pandoro402: `enum_words.py`, `cert402.py`).

Result (paper proof + certified computation): under `hsp`, a two-level 3x+1 cycle with K >= 10^2032 has
K^(7/5) Lambda < 1 (10^3352 with the exponent 5/2 only; C = 1/1000: 10^3308 / 10^3925). Coefficient
kappa(2/5) = 0.995275891, margin 0.004724109. Below the table top 10^10499, so Corollary C holds at 7/5:
past the table a_(n+1) > 10^4199. No new K excluded; the Diophantine gap is unchanged.

Regenerate (stdlib, `python3 -I`; W5.bin / W7.bin go to a scratch directory):

| step | command | time |
|---|---|---|
| words | `work/p402-overlap/enum_words.py 5 W5.bin`, `... 7 W7.bin` | 1 s, 2 min |
| integers | `cert75.py W5.bin W7.bin cert.json --p 5,6,4 --jobs 3` -> `cert.json` (N_55, N_57, N_75 for t = 2, 5/2, 3) | 15 min |
| onset | `onset75.py cert.json [C] [--mixed]` | 10 s; mixed 4 min |
| float cross-check | `crosscheck75.py cert.json [--mixed]` | 1 min |
| control (world c = 2^S - 3^K, two broken inputs) | `control75.py W5.bin W7.bin` | 15 s |
| corollary numbers | `corollary75.py` | 1 s |
| exact normaliser (floats, exploration) | `prep_spec.py W5.bin W7.bin DIR`; `cc -O3 -o spec spec.c -lm`; `spec DIR 20 70` (t = a/8) | 13 s; 5 min |

Key outputs: onset logs in `log/jobs/d198onsetC.log` (C = 1/1000, mixed); spectral runs `log/jobs/d198spec{20,19,A,B}.log`:
coefficient with the exact normaliser 0.9823 at alpha = 0.4 (Frobenius 0.99524), 1.0244 at alpha = 8/19; L = rho^0.22: 0.9800.
