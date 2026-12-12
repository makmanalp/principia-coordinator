#!/usr/bin/env python3
"""Dingus27: two-helper zigzag  B ~ c1,  9c1-1 ~ c2,  9c2-1 ~ 9B-1  (uses E(c1), E(c2); c1,c2 < B),
class-uniform iff lag1 + lag2 + (0,-2) == lag3 (lag = (step difference, odd-step difference)).
Checks the additive charge law D(B) == D(c1) + D(c2) on what it finds."""
import sys, os, random
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from charge import orbit, preds, D
N = int(sys.argv[1]); Ks = [int(k) for k in sys.argv[2].split(",")]; bits = int(sys.argv[3])
random.seed(27)
hs = [random.getrandbits(bits) | (1 << bits) for _ in range(N)]
for K in Ks:
    paid = 0; ex = []; lawok = 0
    for h in hs:
        B = 82 + 576 * h
        oAB = {}
        for v, s, t in orbit(9 * B - 1, K): oAB.setdefault(v, (s, t))
        found = None
        for x, j, b in orbit(B, K):
            for c1, i, a in preds(x, K, B - 1):
                if c1 >= B: continue
                l1 = (i - j, a - b)
                for x2, j2, b2 in orbit(9 * c1 - 1, K):
                    for c2, i2, a2 in preds(x2, K, B - 1):
                        if c2 >= B or c2 == c1: continue
                        l2 = (i2 - j2, a2 - b2)
                        for y, i3, a3 in orbit(9 * c2 - 1, K):
                            if y in oAB:
                                j3, b3 = oAB[y]
                                if (i3 - j3, a3 - b3) == (l1[0] + l2[0], l1[1] + l2[1] - 2):
                                    found = (c1, c2, l1, l2)
                                break
                        if found: break
                    if found: break
                if found: break
            if found: break
        if found:
            paid += 1
            if D(B) == D(found[0]) + D(found[1]): lawok += 1
            if len(ex) < 3: ex.append((h % 64, found[2], found[3], round(found[0] / B, 3), round(found[1] / B, 3)))
    print("K=%d two-helper paid %d/%d = %.3f ; additive charge law held on %d/%d ; ex %s" % (K, paid, N, paid / N, lawok, paid, ex))
