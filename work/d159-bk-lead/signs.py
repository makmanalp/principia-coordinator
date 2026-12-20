"""Which size condition drives the descent?  Tabulate outcomes of every (M)+(G) instance by the signs of
v1 = hP/K - a and v2 = b - rP/K (odd row; these are the 2-adic valuations of the normalized terms),
separately for D>0 and D<0 and for (S) true/false.  Outcome is measured on |cycle minimum|.  Exact."""
from __future__ import annotations

import os
import sys
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from descent import candidates, gaps_of, grows, lyndon, verify


def sgn(x: F) -> str:
    return "+" if x > 0 else "-" if x < 0 else "0"


PMAX = int(sys.argv[1])
tab: Counter = Counter()
ex: dict = {}
for P in range(3, PMAX + 1):
    for w in lyndon(P):
        K = w.count("1")
        if K in (0, P):
            continue
        g, _ = gaps_of(w, "odd")
        if len(g) < 2:
            continue
        world = "D>0" if 2**P > 3**K else "D<0"
        for h, a, r, b, gn in candidates(g, "odd", need_S=False):
            v = verify(g, "odd", h, a, r, b)
            assert v["identity"] and v["same_counts"] and v["value_formula"]
            S = grows("odd", h, a) and grows("odd", r, b)
            if not v["primitive_new"]:
                out = "nonprimitive"
            elif v["rotation"]:
                out = "rotation"
            elif v["absmin_new"] < v["absmin_old"]:
                out = "down"
            elif v["absmin_new"] > v["absmin_old"]:
                out = "up"
            else:
                out = "equal-other"
            key = (world, "S" if S else "notS", sgn(v["val1"]) + sgn(v["val2"]), out)
            tab[key] += 1
            ex.setdefault(key, (w, "".join(map(str, g)), (h, a, r, b), str(v["absmin_old"]), str(v["absmin_new"])))
print(f"odd row, all primitive words P<={PMAX}; key = (world, (S)?, signs of (hP/K-a, b-rP/K), outcome on |min|)")
for k in sorted(tab):
    print(k, tab[k], " e.g.", ex[k])
