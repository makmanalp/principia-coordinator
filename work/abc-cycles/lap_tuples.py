"""Cycle-identity tuples for 3x+d cycles and their r-lap repetitions (stdlib, exact).

For a cycle with odd elements x_0..x_{k-1} (start n0 = x_0), K halvings, and s_j = number of
halvings before odd step j, the cycle identity is
    2^K n0 - 3^k n0 - d * sum_j 3^(k-1-j) 2^(s_j) = 0.
Going round r laps gives the same identity with k -> rk, K -> rK. The tuple is divided by its gcd.
We report: number of terms, sign pattern (one sign against the rest => no vanishing proper subsum),
rad(product of |terms|), max |term|, and log max / log rad.
"""
import math, sys
from functools import reduce

def rad(n):
    n = abs(n); r = 1; p = 2
    while p * p <= n:
        if n % p == 0:
            r *= p
            while n % p == 0: n //= p
        p += 1
    return r * (n if n > 1 else 1)

def rad_of_terms(ts):
    ps = 1
    seen = set()
    for t in ts:
        t = abs(t); p = 2
        while p * p <= t:
            if t % p == 0:
                seen.add(p)
                while t % p == 0: t //= p
            p += 1
        if t > 1: seen.add(t)
    return math.prod(seen)

def odd_cycle(n0, d):
    """Return (k, K, s list) for the 3x+d cycle through odd n0."""
    x, k, K, s = n0, 0, 0, []
    while True:
        s.append(K); x = 3 * x + d; k += 1
        while x % 2 == 0: x //= 2; K += 1
        if x == n0: return k, K, s

def tuple_for(n0, d, r):
    k, K, s = odd_cycle(n0, d)
    S = [s_j + lap * K for lap in range(r) for s_j in s]
    kk, KK = r * k, r * K
    ts = [2 ** KK * n0, -(3 ** kk) * n0] + [-d * 3 ** (kk - 1 - j) * 2 ** S[j] for j in range(kk)]
    assert sum(ts) == 0
    g = reduce(math.gcd, ts)
    ts = [t // g for t in ts]
    pos = sum(1 for t in ts if t > 0); neg = len(ts) - pos
    lone = min(pos, neg) == 1
    R = rad_of_terms(ts); M = max(abs(t) for t in ts)
    return dict(n0=n0, d=d, r=r, k=k, K=K, terms=len(ts), lone_sign=lone, rad=R,
                logmax=math.log(M), ratio=math.log(M) / math.log(R), ts=ts)

CYCLES = [(1, 1), (1, -1), (5, -1), (17, -1), (1, 5), (5, 5), (19, 5), (23, 5), (187, 5), (347, 5)]
if __name__ == "__main__":
    for n0, d in CYCLES:
        for r in (1, 2, 3, 5, 10, 20):
            t = tuple_for(n0, d, r)
            small = t["ts"] if len(t["ts"]) <= 6 else "..."
            print(f"d={d:+d} n0={n0:<4} k={t['k']:<3} K={t['K']:<3} r={r:<3} terms={t['terms']:<4} "
                  f"lone_sign={t['lone_sign']} rad={t['rad']:<12} log(max)/log(rad)={t['ratio']:.3f} {small}")
