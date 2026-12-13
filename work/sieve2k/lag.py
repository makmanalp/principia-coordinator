#!/usr/bin/env python3
"""Why Merge resists: the odd-step lag of the two arms.  Dingus30, stdlib, exact.
Usage: python3 -I lag.py NAME Bc Bs [--sub r m]
After j = v2(Bs)+d forced steps on the class t = r mod 2^d: X = T^j(B) has slope 3^(kX), Y = T^j(9B-1) has slope 3^(kY).
Merged at the class <=> kX = kY and the constants agree.  lag = kX - kY (= odd steps of B minus odd steps of 9B-1 minus 2)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ray29'))
from engine import T
from collections import Counter
def opt(name, n, default=None):
    if name in sys.argv:
        i = sys.argv.index(name); return sys.argv[i + 1:i + 1 + n]
    return default
NAME, Bc, Bs = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); sub = opt('--sub', 2)
if sub: Bc, Bs = Bc + Bs * int(sub[0]), Bs * int(sub[1])
lags = Counter(); zero = 0; n = 0
for l in open(NAME + '.sample.tsv'):
    if l.startswith('#'): continue
    s, d, r = l.split('\t'); d, r = int(d), int(r)
    if s != 'open': continue
    x = T(Bc + Bs * r, Bs << d); y = T(9 * (Bc + Bs * r) - 1, 9 * Bs << d)
    lag = x[1] - y[1]; lags[lag] += 1; n += 1
    # number of depths d' <= d on this branch with lag 0 (a merge needs lag 0 and equal constants)
print('%s: %d open branches at depth %d; lag kX-kY: min %d, median %d, max %d; |lag| <= 2 on %d' %
      (NAME, n, d, min(lags), sorted(lags.elements())[n // 2], max(lags), sum(c for k, c in lags.items() if abs(k) <= 2)))
