#!/usr/bin/env python3
"""Dingus134: short absorbed words for JUMP(delta), delta = 21..24, by a biased search (z letters odd with prob. q),
then constants for DRAFTS.md and an integer replay on real members of cells h = 77..140. Python stdlib.
usage: words.py [N=150000] [SEED=3]   (minimality is NOT claimed)"""
import sys, random, json
from chain import stepc, P3, T
K = 196609
def run(n, a, d):
    for _ in range(n):
        if d & 1: return None
        if a & 1 == 0: a, d = a >> 1, d >> 1
        else: a, d = (3 * a + 1) >> 1, 3 * (d >> 1)
    return a, d
def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 150000
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 3)
    best = {}
    for it in range(N):
        q = rng.choice((0.12, 0.16, 0.2, 0.25))
        st = {d: (0, d, P3[d] - 1) for d in (21, 22, 23, 24)}; wd = 0
        for t in range(1, 81):
            pz = 1 if rng.random() < q else 0; wd |= pz << (t - 1)
            for d in list(st):
                s = stepc(*st[d], pz)
                if s == (0, 0, 0):
                    if d not in best or t < best[d][0]: best[d] = (t, wd)
                    del st[d]
                else: st[d] = s
            if not st or all(t >= best[d][0] for d in st if d in best) and all(d in best for d in st): break
    out = {}
    for d in sorted(best):
        t, wd = best[d]; r = 0
        for i in range(t):
            x = r
            for _ in range(i): x = T(x)
            if (x & 1) != ((wd >> i) & 1): r += 1 << i
        u = ((r + 1) * pow(P3[d], -1, 1 << t)) % (1 << t)       # z = 3^d u - 1 = r mod 2^t
        wz = run(t, P3[d] * u - 1, P3[d] << t); wy = run(t, u - 1, 1 << t)
        jz = bin(wd).count('1'); fails = 0; tested = 0
        for h in range(77, 141):
            if d > h + 2: continue
            E = h + 2; wr = (u * pow(P3[E - d], -1, 1 << t)) % (1 << t); w3 = (17 * pow(2, -h, 243)) % 243
            w0 = wr + (1 << t) * (((w3 - wr) * pow(1 << t, -1, 243)) % 243)
            for m in range(3):
                w = w0 + m * (243 << t)
                if w % 2 == 0: continue
                k = ((1 << h) * w - 17) // 243; B = 10 + 144 * k; tested += 1
                a = 9 * B - 1
                for _ in range(2 + E + t): a = T(a)
                b = (1 << (E - d)) * w - 1; ok = K * b <= B and b > 0
                for _ in range(E - d + t): b = T(b)
                lo = B
                for _ in range(81): lo = T(lo)
                if not (ok and a == b and K * lo <= B and lo > 0): fails += 1
        # lowest point of the upper arm during the word, in bits below its peak (slope): S-rich at cell h iff < head start
        import math
        g = 0.0; mn = 0.0
        for i in range(t):
            g += (math.log2(3) if (wd >> i) & 1 else 0) - 1; mn = min(mn, g)
        out[d] = dict(delta=d, t=t, r=u, x=wz[0], y=wz[1], odd_z=jz, odd_y=jz + d, same=(wz == wy), dip_bits=round(-mn, 2))
        print("delta=%d t=%d  u mod 2^%d = %d\n   run t (3^d*r-1) (3^d*2^t) = run t (r-1) (2^t) = (%d, 3^%d): %s\n   upper-arm dip %.1f bits; replay on %d members of cells 77..140: %d failures"
              % (d, t, t, u, wz[0], jz + d, wz == wy and wz[1] == P3[jz + d], -mn, tested, fails))
    json.dump(out, open("words.json", "w"), indent=1)
main()
