# d155-crossed6 — depth-6 crossed cells on row 82 mod 576 (Pandoro363, 23 Dec 2026)

Part think-018b269fe631; write-up: note n-81ba9059a0 (not copied here).

- `cells.c` — exact DFS for crossed equal-clock cells (T^j c = 9 T^j(9c-1) - 1); `cells_straight.c` the straight analogue.
  `cc -O2 cells.c -lm -o cells; ./cells J LAMPRUNE [USEONLY] [MMAX] > out 2> table` (J=38: 11.3e9 nodes, ~2 min).
- `verify.py` — independent direct-orbit replay + C81 check; `cstar.py` — rational-centre check; `balls.py` — ball union.
- `bound81.py FILTER crossed|straight` — all-j union bound (0.002849 crossed with C81; 0.4264 without; 0.177 straight).
- `check_dp.py` — DP vs brute force, with a mutated-constant control. `explore.py` — Fraction prototype of the walk.
- `table_J38.txt`, `table_straight_J32.txt` — per-(j,m) counts (stderr of the runs).
