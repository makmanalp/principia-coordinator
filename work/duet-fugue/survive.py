"""Survival of backward rounding orbits for 3x+1 two-level candidates (Duet Fugue, stdlib).
For D(0)=v in [1,Vmax]: walk backward from rank 0; prune on (i) D(r) in [v,2v], (ii) D nondecreasing in rank
among visited ranks (virtual rank K carries 2v), (iii) the non-seam digits dF can still be completed to a {1,2}-valued F
(same-sign nonzero digits need an unvisited rank between them). Prints the survival-length distribution.
(i),(ii) are consequences of cycle_convexity (needs its hypotheses hX, hsp); used here as diagnostics only."""
from __future__ import annotations
import sys, math
from bisect import bisect_left, bisect_right, insort
from collections import Counter

def survive(K, S, v, d=1, conv=True, adm=False):
    D = {0: v}; vis = [0]; nz = []  # nz: sorted ranks with nonzero non-seam digit
    dig = {}
    r1 = 0
    for step in range(K):
        r = (r1 - S) % K
        w = (r + S - r1) // K
        t = (2 ** w) * D[r1]
        res = (t * pow(d, -1, 3)) % 3
        if r == K - 1:
            g = {0: 0, 1: 1, 2: 2}[res]   # seam: 0 or 3 when res 0 (take 0; 3 changes val by -1)
        else:
            g = {0: 0, 1: 1, 2: -1}[res]
        val = (t - d * g) // 3
        if adm and w == 1 and r1 != 0 and r != K - 1 and r1 != K - 1 and r != 2 * K - S - 1:
            if (g, dig[r1]) in ((1, -1), (-1, 1)):
                return step, False
        if r == 0:
            return step, (val == v)
        if conv:
            if not (v <= val <= 2 * v):
                return step, False
            k = bisect_left(vis, r)
            lo = vis[k - 1]; hiv = D[vis[k]] if k < len(vis) else 2 * v
            if not (D[lo] <= val <= hiv):
                return step, False
        insort(vis, r); D[r] = val
        if r != K - 1:
            dig[r] = g
            # check alternation around r
            k = bisect_left(nz, r)
            prv = nz[k - 1] if k > 0 else None
            nxt = nz[k] if k < len(nz) else None
            def full_between(a, b):
                return (bisect_left(vis, b) - bisect_right(vis, a)) == (b - a - 1)
            if g != 0:
                if prv is not None and dig[prv] == g and full_between(prv, r):
                    return step, False
                if nxt is not None and dig[nxt] == g and full_between(r, nxt):
                    return step, False
                insort(nz, r)
            else:
                if prv is not None and nxt is not None and dig[prv] == dig[nxt] and full_between(prv, nxt):
                    return step, False
        r1 = r
    return K, False

if __name__ == "__main__":
    S, K, vmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    conv = "noconv" not in sys.argv[4:]
    adm = "adm" in sys.argv[4:]
    lam = S * math.log(2) - K * math.log(3)
    T = (2 / 3) * (math.log(2) + 1 / K) / lam
    lens = Counter(); closed = 0; best = (0, None)
    for v in range(1, vmax + 1):
        L, c = survive(K, S, v, conv=conv, adm=adm)
        lens[L] += 1
        if L > best[0]: best = (L, v)
        closed += c
    mean = sum(k * c for k, c in lens.items()) / vmax
    print(f"S={S} K={K} KLam={K*lam:.4g} T={T:.1f} vmax={vmax} conv={conv} adm={adm} closed={closed} max_survival={best} mean={mean:.2f} log3(T)={math.log(T,3):.2f}")
    print("hist", sorted(lens.items())[:40])
