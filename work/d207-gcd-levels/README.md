# d207-gcd-levels: L-level cycles with gcd(S,K) > 1 (part m-84618974c2ef, Dingus207, 24 Dec 2026)

Scripts for the findings note on extending `TwoLevelGcdCycle.no_gcd_cycle` past `h <= 2`.
Standard library only, exact integers, run with `python3 -I`.

| file | what it does | command | runtime |
|---|---|---|---|
| `dcycles.py` | all cycles of 3x+d met from odd starts < B; prints those with gcd(S,K) > 1 | `python3 -I dcycles.py 200000 5 7 11 13 23 37 47 101 269` | ~10 s |
| `verify.py` | checks the note's statements (crossing lemma A_d, family F, counts C2 and C3, peak bound) on every rotation of every cycle with g > 1, plus negative controls | `python3 -I verify.py 1500 30000 > verify_out.txt` | ~4 min |
| `faithful.py` | exhaustive over level words: all cycles in the family F (d divides 2^(S/g') - 3^(K/g')) for given (K,S) and at most Lmax levels | `python3 -I faithful.py 4 <K,S> ...` (the 37 pairs with 2 <= K <= 10, S <= 3K, g > 1: `faithful_L4_K10.txt`) | ~6 s |
| `search.py` | first exploration: 3x+d cycles with g > 1 and the gap hypothesis |v_i| >= N | `python3 -I search.py 10 5` | ~1 min |

Outputs: `verify_out.txt`, `faithful_L4_K10.txt`.

Witness used in the note: the 3x+13 cycle through 131 (K = 15, S = 24, g = 3, 13 = 2^8 - 3^5),
four levels, with 1445 = 8*179 + 13 and 1637 = 8*203 + 13.
