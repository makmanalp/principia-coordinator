#!/usr/bin/env python3
"""Dingus27 scout experiment (stdlib). Charge D(n) = W(9n-1) - W(n) - 4, W = sigma - 2 t,
sigma = number of T-steps to reach 1, t = number of odd T-steps, T(n)=n/2 or (3n+1)/2.
Part 1: distribution of D on buyers B = 82+576h.
Part 2: for each buyer, class-uniform single helpers c: orbits of c,B merge within K steps,
orbits of 9c-1, 9B-1 merge within K steps, and the two lag vectors agree (so the identity is
affine in h on a residue class). Reports the smallest such c and whether c < B."""
import sys
from collections import Counter
def T(n): return n >> 1 if n % 2 == 0 else (3 * n + 1) >> 1
def W(n):
    s = t = 0
    while n != 1:
        if n & 1: t += 1
        n = T(n); s += 1
    return s - 2 * t
def D(n): return W(9 * n - 1) - W(n) - 4
def orbit(n, K):
    """list of (value, steps, oddsteps) for 0..K steps"""
    out = []; s = t = 0
    for _ in range(K + 1):
        out.append((n, s, t))
        if n & 1: t += 1
        n = T(n); s += 1
    return out
def preds(x, depth, cap):
    """all c with T^i(c) = x, i <= depth, c <= cap: yields (c, i, odd)"""
    stack = [(x, 0, 0)]
    while stack:
        v, i, a = stack.pop()
        yield v, i, a
        if i == depth: continue
        if 2 * v <= cap: stack.append((2 * v, i + 1, a))
        if (2 * v - 1) % 3 == 0:
            p = (2 * v - 1) // 3
            if p % 2 == 1 and p <= cap and p > 0: stack.append((p, i + 1, a + 1))
def helpers(B, K, capmul):
    oB = orbit(B, K); oAB = {v: (s, t) for v, s, t in orbit(9 * B - 1, K)}
    res = {}
    for x, j, b in oB:
        for c, i, a in preds(x, K, capmul * B):
            if c == B: continue
            lag = (i - j, a - b)
            for y, i2, a2 in orbit(9 * c - 1, K):
                if y in oAB:
                    j2, b2 = oAB[y]
                    if (i2 - j2, a2 - b2) == lag:
                        if c not in res or i + j + i2 + j2 < res[c][1]:
                            res[c] = (lag, i + j + i2 + j2)
                    break
    return res
if __name__ == "__main__":
    H = int(sys.argv[1]); K = int(sys.argv[2]); capmul = int(sys.argv[3])
    cnt = Counter(D(82 + 576 * h) for h in range(H))
    print("charge distribution over h<%d:" % H, sorted(cnt.items()))
    paid = 0; rows = []
    for h in range(H):
        B = 82 + 576 * h
        res = helpers(B, K, capmul)
        below = sorted(c for c in res if c < B)
        above = sorted(c for c in res if c > B)
        if below: paid += 1
        rows.append((h, B, D(B), below[:2], [(c, res[c][0]) for c in above[:2]]))
    print("buyers with a smaller class-uniform single helper (K=%d): %d / %d" % (K, paid, H))
    for r in rows[:int(sys.argv[4]) if len(sys.argv) > 4 else 40]:
        print(r)
    # which h classes mod 2^m are always paid
    for m in range(1, 9):
        good = [r for r in range(2 ** m) if all(rows[h][3] for h in range(r, H, 2 ** m))]
        print("mod", 2 ** m, "always-paid residues of h:", good[:20], len(good))
