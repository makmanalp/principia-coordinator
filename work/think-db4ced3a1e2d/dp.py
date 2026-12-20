"""Exact DP for max constant term of compositions of x -> (3^q x + c)/2.

Letters: G0 (q=0,c=g), G1 (q=1,c=g), B0 (q=0,c=-2), B1 (q=1,c=-2), start x=0.
All maps are increasing, so V(state) = max over last letter of f(V(state - letter)).
Compare with best 4-phase word B0^b0 G0^g0 G1^g1 B1^b1.
"""
from fractions import Fraction as F
import sys


def run(g: F, R: int, K: int, H: int) -> list[tuple[int, int, int, F, F]]:
    V: dict[tuple[int, int, int, int], F] = {(0, 0, 0, 0): F(0)}
    maps = [((1, 0, 0, 0), 1, g), ((0, 1, 0, 0), 3, g), ((0, 0, 1, 0), 1, F(-2)), ((0, 0, 0, 1), 3, F(-2))]
    # iterate by total length
    for L in range(1, R + H + 1):
        for a in range(0, H + 1):
            for b in range(0, H + 1 - a):
                for c in range(0, R + 1):
                    d = L - a - b - c
                    if d < 0 or c + d > R or b + d > K:
                        continue
                    best = None
                    for (da, db, dc, dd), m, cc in maps:
                        p = (a - da, b - db, c - dc, d - dd)
                        if min(p) < 0 or p not in V:
                            continue
                        v = (m * V[p] + cc) / 2
                        if best is None or v > best:
                            best = v
                    if best is not None:
                        V[(a, b, c, d)] = best

    def four(b0: int, g0: int, g1: int, b1: int) -> F:
        x = F(0)
        for m, cc, n in ((1, F(-2), b0), (1, g, g0), (3, g, g1), (3, F(-2), b1)):
            for _ in range(n):
                x = (m * x + cc) / 2
        return x

    out = []
    for r in range(0, R + 1):
        for k in range(0, K + 1):
            for h in range(0, H + 1):
                dp = None
                fp = None
                for g1 in range(0, min(h, k) + 1):
                    b1 = k - g1
                    if b1 < 0 or b1 > r:
                        continue
                    g0, b0 = h - g1, r - b1
                    v = V.get((g0, g1, b0, b1))
                    if v is None:
                        continue
                    dp = v if dp is None or v > dp else dp
                    f = four(b0, g0, g1, b1)
                    fp = f if fp is None or f > fp else fp
                if dp is not None:
                    out.append((r, k, h, dp, dp - fp))
    return out


if __name__ == "__main__":
    gs = [F(s) for s in sys.argv[1].split(",")]
    R, K, H = map(int, sys.argv[2:5])
    for g in gs:
        res = run(g, R, K, H)
        bad = [(r, k, h, gain) for r, k, h, _, gain in res if gain > 0 and h >= k + 2]
        tot = sum(1 for r, k, h, _, _ in res if h >= k + 2)
        print(f"gamma={g}: cases h>=k+2: {tot}, positive gain: {len(bad)}")
        for t in bad[:12]:
            print("   r,k,h,gain =", t[:3], t[3], float(t[3]))
        # threshold table: minimal h0 such that gain=0 for all h>=h0 in range
        thr = {}
        for r, k, h, _, gain in res:
            if gain > 0:
                thr[(r, k)] = max(thr.get((r, k), -1), h)
        worst = max(((h - k, r, k) for (r, k), h in thr.items()), default=None)
        print("   max (h-k) with positive gain:", worst)
