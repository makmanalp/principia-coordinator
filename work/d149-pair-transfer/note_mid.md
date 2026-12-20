## 4. Bad density carried by the survivors (Computed, survivors_bad.py)

$f$ = [orbit reaches 1] in each world; $n < 2^j$; b10 and b01 are the two orientation counts. Every bad $n$ lies in a surviving class, so the last column is at most 1.

| world | pair, start | $j$ | $s_j$ | b10$/2^j$ | b01$/2^j$ | (b10+b01)/survivors |
|---|---|---|---|---|---|---|
| 3x−1 | (1; 0, 1), (1, 1) | 8 | 0.8359 | 0.2500 | 0.2109 | 0.551 |
| | | 12 | 0.7913 | 0.1846 | 0.1777 | 0.458 |
| | | 16 | 0.7634 | 0.1636 | 0.1642 | 0.429 |
| | | 20 | 0.7436 | 0.1533 | 0.1525 | 0.411 |
| 3x−1 | (2; 1, 3), (1, −5) | 12 | 0.8743 | 0.1824 | 0.1904 | 0.426 |
| | | 16 | 0.8365 | 0.1700 | 0.1731 | 0.410 |
| | | 20 | 0.8106 | 0.1615 | 0.1619 | 0.399 |
| 3x+5 | (4; 5, 10), (0, 5), on the sheet | 8 | 0.6797 | 0.0820 | 0.1094 | 0.282 |
| | | 12 | 0.6396 | 0.0745 | 0.0764 | 0.236 |
| | | 16 | 0.6149 | 0.0676 | 0.0696 | 0.223 |
| 3x+5 | (1; 0, 1), (1, 4), off the sheet | 12 | 1 | 0.1270 | 0.1233 | 0.250 |
| | | 18 | 1 | 0.1236 | 0.1233 | 0.247 |
| 3x+5 | (2; 1, 3), (1, 7), off the sheet | 18 | 1 | 0.1225 | 0.1224 | 0.245 |
| 3x+1 | (1; 0, 1), (1, 2) | 18 | 0.4505 | 0 | 0 (only $n=0$) | 0 |

Density of $f=1$: 0.328 in 3x−1 and 0.141 in 3x+5. Independent labels would give $2\lambda(1-\lambda) = 0.441$ and $0.242$. So in both control worlds the surviving pairs are close to independent, and the two orientations are balanced. Finite evidence only.

