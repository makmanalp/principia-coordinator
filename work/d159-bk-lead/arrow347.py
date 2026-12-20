"""Is there a universal linear arrow (2,3-smooth coefficients, all lags) between the two (27,17) cycles of 3x+5?
Also: denominators of the unique rational rule, and whether they are prime to D = 5077565 = 5 * 1015513."""
from __future__ import annotations

import os
import sys
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from controls_lib import orbit_word
from descent import gaps_of
from universal_lib import dates, inv_int, strip6

D = 2**27 - 3**17
for src, dst in ((347, 187), (187, 347), (23, 19), (19, 23)):
    ws, _ = orbit_word(src, 5)
    wd, _ = orbit_word(dst, 5)
    P = len(ws)
    for row in ("odd", "even"):
        n = ws.count("1") if row == "odd" else ws.count("0")
        sc = (lambda t: 2**t) if row == "odd" else (lambda t: 2**t * 3 ** (2 * P - t))
        g, _ = gaps_of(ws, row)
        t = dates(g, 2 * n)
        adj, det = inv_int([[sc(t[i + j]) for j in range(n)] for i in range(n)])
        q = strip6(det)
        g2, _ = gaps_of(wd, row)
        t2 = dates(g2, 2 * n)
        res = []
        for s in range(n):
            u = [sc(t2[i + s]) for i in range(n)]
            num = [sum(a * b for a, b in zip(r, u)) for r in adj]
            den = 1
            for x in num:
                dd = q // gcd(q, abs(x))
                den = den * dd // gcd(den, dd)
            res.append(den)
        best = min(res)
        Dw = 2**P - 3 ** ws.count("1")
        print(f"{src}->{dst} {row}: 6-free part of det M has {q.bit_length()} bits, gcd(q,D)={gcd(q, Dw)}; "
              f"least 6-free coefficient denominator over rotations: {best if best < 10**12 else str(best.bit_length()) + ' bits'}; "
              f"universal arrow: {best == 1}; denominator prime to D: {gcd(best, Dw) == 1}")
