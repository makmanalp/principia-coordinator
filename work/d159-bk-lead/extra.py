"""(1) Integer cycles by counts in the control worlds (exact): 3x-1 at (3,2), (11,7); 3x+5 at (5,3), (27,17).
(2) D<0 near-critical extension: outcomes of all (S),(M),(G) instances at K = least K with 3^K > 2^P."""
from __future__ import annotations

import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from descent import candidates, gaps_of, kcrit, lyndon, values, verify


def numer0(w: str) -> int:
    """N with x_0 = N/(2^P - 3^K) (world 1)."""
    A, B, den = 1, 0, 1
    for c in w:
        if c == "1":
            A, B, den = 3 * A, 3 * B + den, 2 * den
        else:
            den *= 2
    return B


for d, P, K in ((-1, 3, 2), (-1, 11, 7), (5, 5, 3), (5, 27, 17)):
    D = 2**P - 3**K
    out = []
    nw = 0
    for w in lyndon(P):
        if w.count("1") != K:
            continue
        nw += 1
        if (d * numer0(w)) % D == 0:
            out.append(sorted(abs(d * v) for v in values(w))[0])
    print(f"world 3x{d:+d}, counts ({P},{K}), D={D}: {nw} primitive words, integer cycles with minima {sorted(out)}", flush=True)

PMAX = int(sys.argv[1])
tab: Counter = Counter()
ex = {}
for P in range(3, PMAX + 1):
    K = kcrit(P) + 1
    if K >= P:
        continue
    for w in lyndon(P):
        if w.count("1") != K:
            continue
        g, _ = gaps_of(w, "odd")
        for h, a, r, b, gn in candidates(g, "odd"):
            v = verify(g, "odd", h, a, r, b)
            s = lambda x: "+" if x > 0 else "-" if x < 0 else "0"  # noqa: E731
            out = ("nonprimitive" if not v["primitive_new"] else "rotation" if v["rotation"] else
                   "down" if v["absmin_new"] < v["absmin_old"] else "up")
            key = (s(v["val1"]) + s(v["val2"]), out, "fwd@i0" if v["fwd_at_i0"] else "bwd@i0")
            tab[key] += 1
            ex.setdefault(key, (w, "".join(map(str, g)), (h, a, r, b), str(v["absmin_old"]), str(v["absmin_new"])))
    print(f"P={P} K={K} done", dict(tab), flush=True)
for k in sorted(tab):
    print(k, tab[k], ex[k])
