# d195-onset (Dingus195, part think-5c77073b4af9)

Explicit onset for (F1) and for K^(7/5) Lambda -> 0 on two-level 3x+1 cycles. Findings note n-f852573eba.
All scripts are stdlib; run with `python3 -I`. Nothing here is Lean-checked.
Input table: `../d190-convergent/cf_log2_3.txt` (20529 partial quotients of log_2 3).

| file | what it does | command |
|---|---|---|
| cfcheck.py | second, independent certificate of the table (atanh(1/5), atanh(1/7) series, cylinder test); largest quotients; max(a_(n+1)+2) over odd n per range | `python3 -I cfcheck.py ../d190-convergent/cf_log2_3.txt 70400` (12 s) |
| f1_rows.py | checks C1..C7 and hnum of `no_two_level_cycle_lam` for 10^2000 <= K <= 10^10499 with (d,n,k,L) = (12000,86,35,44030); other constants as arguments (broken inputs: `8000 81 33 44030`, `12000 86 34 44030`, `12000 86 35 44000`) | `python3 -I f1_rows.py ../d190-convergent/cf_log2_3.txt` |
| f1_allk.py | samples the all-K row (n = floor(log_3 K), d = floor(K^(1/11))) in exact integers, and the Rhin spacing margin | `python3 -I f1_allk.py` |
| onset75.py | first K at which inequality (1) of n-f892b33831 can bite, as a function of the unstated constant E0 (floats) | `python3 -I onset75.py` |
| margin4.py | margin of the four-rank count of n-141b239d75 as a function of alpha, from the fiber histograms printed in that note (floats) | `python3 -I margin4.py` |

Results: max(a_(n+1)+2) = 8230 at odd n = 4311 (K ~ 10^2234) for q_n <= 10^10499; all checks true;
margin of the 7/5 certificate 0.00409 (onset 10^1971 at E0 = 0, about 10^120 per base-3 digit of E0).
Delegated Lean parts: lean-3ea1c24938fb (band 10^2000..10^10499), lean-b4af0176667a (all-K F1, d^11 <= K).
