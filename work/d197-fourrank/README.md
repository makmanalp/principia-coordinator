# d197-fourrank: four-rank count for two-level cycles, every constant explicit

Part think-ea47576c85b6 (Dingus197, Fable 5.2). Findings note: n-f2d1a2e084. Delegated Lean: lean-41fa17651849 (Lemma R).
Nothing here is Lean-checked beyond the landed names the note cites.

Result (paper proof + certified computation): under the spacing hypothesis `hsp` of the landed convexity theorem,
a two-level 3x+1 cycle with K >= 10^50 has K^1.30 * Lambda < 1, and with K >= 10^9900 has K^(11/8) * Lambda < 1
(Lambda = S ln 2 - K ln 3). With n-f852573eba and Rhin's bound: a two-level cycle with K >= 10^10 needs K > 10^10499
at an odd convergent of log_2 3 with a_(n+1) > 10^3936. No new range of K is excluded.

All scripts are stdlib; run with `python3 -I work/d197-fourrank/<script>`.

| file | what | time |
|---|---|---|
| `fibers.py` (`--brute5`) | enumerates block words (rows 0,1,3,7; lengths 5, 7), fiber histograms -> `fibers.json` | 1 s |
| `iv.py` | interval arithmetic on `decimal` (50 digits, directed rounding) | - |
| `margin.py` | certified kappa(alpha) table; all-integer certificate at alpha = 3/10 | few s |
| `onset.py [C]` | certified onset table K_0(alpha) for K^(1+alpha) Lambda < C (default C = 1; `1/1000`) and tail check; broken input alpha = 19/50 | 2 min |
| `crosscheck.py` | independent float evaluation of the row inequality on a grid | 10 s |
| `control.py` | world c = 2^S - 3^K: exact-integer check of Lemma R and the block recurrences on random cycles; two broken inputs | 20 s |
| `corollary.py` | size conditions and `hsp_of_measure` numerics for Corollary C | 1 s |

Key numbers: kappa(3/10) in [0.852570738, 0.852570740] (margin 0.147429); kappa(3/8) = 0.998940 (margin 0.001060);
margin > 0 at 0.3755, < 0 at 0.3756. Onsets (C = 1), log10 K_0: 23.09 (1/5), 28.66 (1/4), 49.58 (3/10), 96.65 (1/3),
161.90 (7/20), 282.44 (9/25), 858.50 (37/100), 1905.73 (373/1000), 3275.64 (187/500), 9899.86 (3/8).
Job logs: `log/jobs/d197onset.log`, `log/jobs/d197onsetC.log`.
