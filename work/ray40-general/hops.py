"""Hop geometry: each hop joins labels u = a_u + 3^k_u t and v = a_v + 3^k_v t.  With dk = k_u - k_v >= 0 (swap if needed)
N_u = 3^dk N_v + mu, mu = a_u - 3^dk a_v.  Histogram of dk and of |mu| bits, per distinct hop and weighted by leaves;
also the birth depth of the contact (first depth on the leaf's branch where the two forms agree).
usage: hops.py OUTDIR [every=25]"""
import sys, os
from collections import Counter
out = sys.argv[1]; every = int(sys.argv[2]) if len(sys.argv) > 2 else 25
with open(os.path.join(out, "labels.txt")) as f:
    nv, nc = map(int, f.readline().split())
    L = [tuple(map(int, f.readline().split())) for _ in range(nv)]
def geom(u, v):
    (a, k, _), (b, m, _) = L[u], L[v]
    if k < m: a, k, b, m = b, m, a, k
    return k - m, a - 3 ** (k - m) * b
def birth(u, v, res, d):
    (a, k, _), (b, m, _) = L[u], L[v]
    x, y, sx, sy = a + 3 ** k * res, b + 3 ** m * res, k, m
    for i in range(d + 1):
        if x == y and sx == sy: return i
        if x & 1: x = (3 * x + 1) >> 1; sx += 1
        else: x >>= 1
        if y & 1: y = (3 * y + 1) >> 1; sy += 1
        else: y >>= 1
    return -1
dk = Counter(); mub = Counter(); gap = Counter(); arm = Counter(); n = 0; cur = None; small = Counter()
for l in open(os.path.join(out, "wit.txt")):
    w = l.split()
    if w[0] == "L":
        n += 1; cur = (int(w[1]), int(w[2])) if n % every == 0 else None
    elif cur:
        u, v = int(w[1]), int(w[2]); g = geom(u, v)
        dk[g[0]] += 1; mub[abs(g[1]).bit_length() // 4 * 4] += 1
        if abs(g[1]) < 4096: small[g] += 1
        b = birth(u, v, cur[0], cur[1]); gap[min(cur[1] - b, 12) if b >= 0 else -1] += 1
tot = sum(dk.values())
print("hops sampled", tot)
print("dk:", sorted(dk.items()))
print("|mu| bits (bucket 4):", sorted(mub.items()))
print("leaf depth - contact birth depth:", sorted(gap.items()))
print("small offsets (dk, mu):", small.most_common(25))
