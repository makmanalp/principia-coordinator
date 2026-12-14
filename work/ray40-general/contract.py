"""R_d contraction with the open classes tracked.  Open node = proper prefix of a leaf.
For k in 1..8: cutoff d0(k) = least d0 with R_(d+k) < R_d for all d >= d0 with R_d > 0.
Local view: for each open class v at depth d, N_k(v) = number of open classes below it at depth d+k.
usage: contract.py LEAVES.txt"""
import sys
from collections import defaultdict
open_ = defaultdict(set); maxd = 0
for l in open(sys.argv[1]):
    if l.startswith("#") or not l.strip(): continue
    res, d = map(int, l.split()); maxd = max(maxd, d)
    for i in range(d - 1, -1, -1):
        r = res & ((1 << i) - 1)
        if r in open_[i]: break
        open_[i].add(r)
R = [len(open_[d]) for d in range(maxd + 1)]
print("R_d:", R)
for k in range(1, 9):
    bad = [d for d in range(maxd) if R[d] > 0 and (R[d + k] if d + k <= maxd else 0) >= R[d]]
    print("k=%d: R_(d+k) < R_d for all d >= %d   (last failure at d = %s)" % (k, (bad[-1] + 1) if bad else 0, bad[-1] if bad else "-"))
print("local: depth d | R_d | k | mean N_k | share of open classes with N_k >= 1 | share with N_k >= 2^k/2 | max N_k")
for k in (1, 2, 4, 7):
    for d in range(18, maxd, 4):
        if not R[d] or d + k > maxd: continue
        cnt = defaultdict(int)
        for r in open_[d + k]: cnt[r & ((1 << d) - 1)] += 1
        n = R[d]; vals = list(cnt.values())
        print("%2d %7d %d %6.3f %6.3f %6.3f %4d" % (d, n, k, sum(vals) / n, len(vals) / n, sum(1 for v in vals if 2 * v >= 2 ** k) / n, max(vals) if vals else 0))
# survivors: the open classes of the last 6 depths
for d in range(max(0, maxd - 6), maxd):
    print("open at depth", d, ":", sorted(open_[d])[:12])
