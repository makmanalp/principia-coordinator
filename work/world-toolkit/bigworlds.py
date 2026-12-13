#!/usr/bin/env python3 -I
"""Least false caller in the worlds d = 2^p - 3^k (Dingus43): do worlds that carry a high cycle also have low false callers?
usage: bigworlds.py p,k [p,k ...]   For each: d = 2^p - 3^k; callers n = d mod 9, n > 0, gcd(n, d) = 1, in increasing order,
until the first with label(n) != label(9n - d) (at most 400 callers); cycles are reported by least element x = label/d and length."""
import sys
from math import gcd
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from wt import World
for a in sys.argv[1:]:
    p, k = map(int, a.split(","))
    d = (1 << p) - 3 ** k
    W = World(d, lim=1 << 22, maxsteps=3 * 10 ** 8)
    n, tested, first = d % 9 or 9, 0, None
    while tested < 400 and first is None:
        if gcd(n, d) == 1:
            tested += 1
            la, lb = W.label(n), W.label(9 * n - d)
            if la != lb:
                first = (n, la, lb)
        n += 9
    cyc = "  ".join("x_min=%.4g len %d" % (l / d, c) for l, c in sorted(W.cycles.items()))
    if first:
        n0, la, lb = first
        pa, ca, ma, _ = W.orbit_cert(n0)
        pb, cb, mb, _ = W.orbit_cert(9 * n0 - d)
        print("(p,k)=(%d,%d) d=%d (%d bits): least false caller n0=%d, x0=%.3g (caller number %d); arms enter cycles with x_min %.4g / %.4g after %d / %d steps (max x %.4g / %.4g); cycles met so far: %s"
              % (p, k, d, d.bit_length(), n0, n0 / d, tested, la / d, lb / d, pa, pb, ma / d, mb / d, cyc))
    else:
        print("(p,k)=(%d,%d) d=%d: no false caller among the first %d callers; cycles met: %s" % (p, k, d, tested, cyc))
    sys.stdout.flush()
