#!/usr/bin/env python3 -I
"""How many helpers of a pool are false at world points (Pandoro62).  For N1 / never-closes: an N1 point needs ALL pool
helpers true at a false buyer.  usage: pool_census.py POOL A S d N   (t = j/d, j = 1..N, j % d != 0 for |d| > 1)"""
import sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from n1_check import make_label  # own module, same folder
import gzip
pool, A, S, d, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
op = gzip.open if pool.endswith(".gz") else open
H = [(int(w[0]), int(w[1])) for w in (l.split("\t") for l in op(pool, "rt")) if w[0].lstrip("-").isdigit()]
label = make_label(d)
fb, tb = [], []
for j in range(1, N + 1):
    if abs(d) > 1 and j % d == 0:
        continue
    nB = d * A + S * j
    nf = sum(1 for X, Y in H if label(d * X + Y * j) != label(9 * (d * X + Y * j) - d))
    (tb if label(nB) == label(9 * nB - d) else fb).append(nf)
n = len(H)
print("pool %d  d=%d  points %d: buyer false %d, true %d" % (n, d, len(fb) + len(tb), len(fb), len(tb)))
if fb:
    print("  false buyers: false helpers min %d  mean %.1f (%.1f%% of pool)  max %d; points with 0 false helpers: %d" % (min(fb), sum(fb) / len(fb), 100 * sum(fb) / len(fb) / n, max(fb), fb.count(0)))
if tb:
    print("  true buyers : false helpers min %d  mean %.1f (%.1f%% of pool)  max %d; points with 0 false helpers: %d" % (min(tb), sum(tb) / len(tb), 100 * sum(tb) / len(tb) / n, max(tb), tb.count(0)))
