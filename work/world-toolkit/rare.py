#!/usr/bin/env python3 -I
"""Rare-cycle worlds: basin shares among callers and the least false caller with a larger cap (Dingus43).
usage: rare.py SIGN CAP d1 d2 ...   (callers n = d mod 9, gcd(n,d) = 1, |n| <= CAP; shares over the first 100000 callers)"""
import sys
from collections import Counter
from math import gcd
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from wt import World
sign, cap = int(sys.argv[1]), int(sys.argv[2])
for d in map(int, sys.argv[3:]):
    W = World(d, lim=1 << 23)
    n = d % 9 or 9
    if sign < 0:
        n -= 9 * ((n // 9) + 1)
    share, pairs, first, tested = Counter(), Counter(), None, 0
    while abs(n) <= cap:
        if gcd(n, d) == 1:
            tested += 1
            if tested <= 100000 or first is None:
                a, b = W.label(n), W.label(9 * n - d)
                if tested <= 100000:
                    share[a] += 1
                if a != b and first is None:
                    first = (n, a, b)
            elif first is not None:
                break
        n += 9 * sign
    tot = sum(share.values())
    print("d=%d sign %+d: callers tested %d; cycle shares among first %d callers: %s" % (d, sign, tested, tot, "  ".join("%d:%.5f" % (k, v / tot) for k, v in share.most_common())))
    if first:
        pa, ca, ma, la = W.orbit_cert(first[0])
        pb, cb, mb, lb = W.orbit_cert(9 * first[0] - d)
        print("   least false caller n0=%d x0=%.3f labels %d/%d; certificate: %d+%d steps (max %d bits), %d+%d steps (max %d bits)" % (first[0], first[0] / d, la, lb, pa, ca, ma.bit_length(), pb, cb, mb.bit_length()))
    else:
        print("   NO false caller with |n| <= %d (|x| <= %.0f); primitive cycles known: %s" % (cap, cap / d, sorted(l for l in W.cycles if gcd(l, d) == 1)))
    sys.stdout.flush()
