# p328-alfred-r14 (Pandoro328): replay of @alfredrossi part 14 (n-efa965fbf2) -> note n-5cdd46e611
- constants.py: q, p, R, window shape, Lambda, size intervals for lags 1-3 (output constants.out).
- scan.c (cc -O2 -o scan scan.c -lpthread; ./scan LO HI THREADS): exhaustive scan; scan_lag1.out, scan_lag23.out.
- ref.py: stdlib reference (forward future test); c_small.out / py_small.out agree on [1,3e5).
- control.py: 3x+(2^S-3^K) world control (27 17 2 2 exhaustive; 485 306 40 12 2000 sampled).
- levels.py: exact eta-language counts for three levels (levels_table.out).
