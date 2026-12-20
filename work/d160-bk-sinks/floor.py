"""World-blind floor.  G(w) = 6-free part of gcd(N(w), D), D = 2^P - 3^K.  Any arrow w -> w* certified with
2,3-smooth denominators (linear or block) carries integrality in every world 3x+d, so it needs G(w) | G(w*).
GCD-SINK: a word with no word of smaller minimum whose G is a multiple of G(w).  These are exactly the least
cycle words of the worlds 3x+d, d | D (d = D/G), and no such rule can reduce them.   usage: floor.py P K [P K ..]"""
from __future__ import annotations

import os
import sys
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ringlib import minimum, strip6, words
from keys_lib import numer_rot

args = [int(x) for x in sys.argv[1:]]
for P, K in zip(args[::2], args[1::2]):
    D = 2**P - 3**K
    ws = words(P, K)
    rows = sorted((minimum(w), w, strip6(gcd(numer_rot(w), D))) for w in ws)
    seen: list[int] = []
    sinks = []
    hist: dict[int, int] = {}
    for mn, w, g in rows:
        hist[g] = hist.get(g, 0) + 1
        if not any(s % g == 0 for s in seen):
            sinks.append((g, w, mn))
        if g not in seen:
            seen.append(g)
    print(f"({P},{K}) D = {D}: words {len(ws)}; G = 1: {hist.get(1, 0)}; G > 1: {len(ws) - hist.get(1, 0)}; "
          f"gcd-sinks {len(sinks)}: " + "; ".join(f"G={g} d={D // g} {w} min={float(mn):.3f}" for g, w, mn in sinks[:8]), flush=True)
