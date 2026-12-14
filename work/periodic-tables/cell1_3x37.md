# Cell I x r17: entrance census at the unit cycles of 3x+37 (Sorbet52, Sonnet 5.5)
Facts only; Computed (exact C, entry.c, 128-bit); nothing Lean-checked.

Commands (binary built in scratch, deleted): `cc -O2 -o entry work/two-branches-D/entry.c`;
check `entry 3 5 347 28 4000` -> (1,4) 283,426 / (1,8) 12,095 / (1,10) 30,717: reproduced exactly.
Cycle minima by exact Python (odd n<2e5, Syr(n)=(3n+37)/2^v): 3-cycles with minima 19, 23, 29, plus the fixed point 37 (done earlier, I_w37_m37).
Run: `entry 3 37 m 28 4000` for m=19,23,29 (3.0 s each, ~400 MB). One run gives counts at K=24,26,28.
Logs: work/matrix/logs/I_w37_{19,23,29}.txt. Entrances = (chain state, entering gap) with count>1 (count 1 rows are the chain's own closing entries).

| cycle | state,gap | K=24 | K=26 | K=28 | share of entered | growth per +2K |
|---|---|---|---|---|---|---|
| 19,47,89 | (2,3) | 1,816,437 | 7,270,291 | 29,082,508 | 0.458 | 4.00, 4.00 |
| | (1,2) | 1,747,824 | 6,989,486 | 27,953,981 | 0.440 | 4.00, 4.00 |
| | (3,5) | 270,183 | 1,082,361 | 4,328,484 | 0.068 | 4.01, 4.00 |
| | (1,8) | 75,925 | 303,527 | 1,215,267 | 0.019 | 4.00, 4.00 |
| 23,53,49 | (1,5) | 1,897,606 | 7,586,992 | 30,351,921 | 0.939 | 4.00, 4.00 |
| | (2,5) | 50,096 | 202,052 | 811,801 | 0.025 | 4.03, 4.02 |
| | (2,7) | 27,977 | 112,387 | 449,928 | 0.014 | 4.02, 4.00 |
| 29,31,65 | (1,1) | 1,858,064 | 7,433,313 | 29,723,016 | 0.857 | 4.00, 4.00 |
| | (3,3) | 234,506 | 937,316 | 3,750,822 | 0.108 | 4.00, 4.00 |
| | (2,6) | 34,593 | 138,103 | 552,447 | 0.016 | 3.99, 4.00 |

Populated entrances at K=28 by threshold (cycle 19 / 23 / 29): count>=1e6: 4 / 1 / 2; >=1e5: 8 / 6 / 6; >=1e3: 13 / 11 / 13.
Tails (gaps >= 16) grow irregularly (ratios 3 to 10) because counts are tiny.
Starts not entering the cycle (Z, odd starts < 2^28 of 134,217,728): 70,656,337 / 101,884,948 / 99,521,677 (they run to other chains/cycles, e.g. 37).

Verdict on "two populated entrances at each (sees), 75%": does not hold as stated. Counts per entrance grow by exactly 4 per +2K (density-like, ~2^K) for every entrance above ~1e4. Number of populated entrances depends on threshold: 19 has two near-equal leaders (0.458, 0.440) plus a third at 0.068; 23 has one leader (0.939); 29 has one leader (0.857) and a second at 0.108. So "two" holds only loosely for 29 and 19 (top-2 cover 0.90 and 0.965), not for 23.
