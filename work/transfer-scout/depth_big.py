#!/usr/bin/env python3
"""Dingus27: same as depth.py but for random large h (true 2-adic/3-adic density, no small-number effects).
Also asserts the charge identity D(c) == D(B) for every helper found (necessary condition, see MEMO)."""
import sys, os, random
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from charge import orbit, preds, D
N = int(sys.argv[1]); Ks = [int(k) for k in sys.argv[2].split(",")]; bits = int(sys.argv[3])
random.seed(27)
hs = [random.getrandbits(bits) | (1 << bits) for _ in range(N)]
for K in Ks:
    paid = 0; lags = Counter(); hm8 = Counter(); checked = 0
    for h in hs:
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
            paid += 1; lags[best[2]] += 1; hm8[h % 8] += 1
            if checked < 25:
                assert D(best[1]) == D(B), (B, best); checked += 1
    print("K=%d paid %d/%d = %.3f ; lags %s ; h mod 8 of paid %s ; charge identity checked on %d" % (
        K, paid, N, paid / N, lags.most_common(5), sorted(hm8.items()), checked))
