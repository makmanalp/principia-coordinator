#!/usr/bin/env python3
"""Dingus27 round 2: for buyers with a smaller row-314 helper chain (mode rowlt, m<=1), print which sub-row each
helper lies in (c mod 576 / 2304 / 4608), so the exact fee comparison can be done by someone holding the price table."""
import sys, os, random
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from zz_real import orbit, search, Budget, D
N, K = int(sys.argv[1]), int(sys.argv[2])
random.seed(27); hs = [random.getrandbits(40) | (1 << 40) for _ in range(N)]
sub = Counter(); lagc = Counter(); n1 = 0
def subrow(c):
    if c % 576 == 82: return '82 mod 576 (buyer family)'
    if c % 2304 == 2098: return '2098 mod 2304'
    if c % 4608 == 946: return '946 mod 4608'
    if c % 4608 == 370: return '370 mod 4608 (Raised)'
    return 'other 370 mod 576: %d mod 4608' % (c % 4608)
for h in hs:
    B = 82 + 576 * h; oAB = {}
    for v, s, t in orbit(9 * B - 1, K): oAB.setdefault(v, (s, t))
    try: r = search(B, (0, 0), [], 1, B, oAB, K, 'rowlt', [0, 10**9])
    except Budget: continue
    if r:
        n1 += 1; c, e, lag = r[0]
        assert D(B) == e * D(c)
        sub[subrow(c)] += 1; lagc[(e, lag)] += 1
        print("h=%d h%%64=%d h%%729=%d eps=%+d lag=%s c/B=%.4f c%%4608=%d sub=%s" % (h, h % 64, h % 729, e, lag, c / B, c % 4608, subrow(c)), flush=True)
print("K=%d: %d of %d buyers have a smaller row-314 single helper; sub-rows %s; lags %s" % (K, n1, N, sorted(sub.items()), lagc.most_common(6)))
