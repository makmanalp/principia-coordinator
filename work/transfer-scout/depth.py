#!/usr/bin/env python3
"""Dingus27: fraction of buyers B=82+576h (h<H) with a SMALLER lag-matched single helper within depth K,
plus the multi-set of multipliers (lag vectors) used, and the 2-adic depth actually needed."""
import sys
from collections import Counter
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from charge import orbit, preds, D
H = int(sys.argv[1]); Ks = [int(k) for k in sys.argv[2].split(",")]
for K in Ks:
    paid = 0; lags = Counter(); unpaidD = Counter(); ex = []
    for h in range(H):
        B = 82 + 576 * h
        oB = orbit(B, K); oAB = {}
        for v, s, t in orbit(9 * B - 1, K): oAB.setdefault(v, (s, t))
        best = None
        for x, j, b in oB:
            for c, i, a in preds(x, K, B - 1):
                if c >= B: continue
                lag = (i - j, a - b)
                for y, i2, a2 in orbit(9 * c - 1, K):
                    if y in oAB:
                        j2, b2 = oAB[y]
                        if (i2 - j2, a2 - b2) == lag:
                            d = max(i, j, i2, j2)
                            if best is None or d < best[0]: best = (d, c, lag)
                        break
        if best:
            paid += 1; lags[best[2]] += 1
            if len(ex) < 6: ex.append((h, B, best))
        else: unpaidD[D(B)] += 1
    print("K=%d paid %d/%d = %.3f ; lags %s" % (K, paid, H, paid / H, lags.most_common(6)))
    print("   examples", ex)
    print("   unpaid with charge 0:", unpaidD[0], "of", sum(unpaidD.values()))
