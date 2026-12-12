#!/usr/bin/env python3
"""Random 2-adic branches under a fixed list: for N random residues t mod 2^D follow the single path (same rule as
mycheck.c restricted to that path; equal forms are joined) and record the depth at which the arms join.
The share of samples still open at depth d is an unbiased estimate of R_d / 2^d.  Exact integers; random.Random(SEED).
Usage: pypy3 -I sample.py LABELS N D SEED OUT.tsv"""
import sys, random
labels, N, D, seed, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
rows = [tuple(map(int, l.split())) for l in open(labels)][1:]
ncomp = max(r[2] for r in rows) + 1
P3 = [3**i for i in range(600)]
rng = random.Random(seed); res = []
fh = open(out, 'w'); fh.write('# residue t mod 2^%d\tdepth at which the arms join (0 = open at depth %d)\n' % (D, D))
for it in range(N):
    ts = rng.getrandbits(D); par = list(range(ncomp))
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    cur = {}
    for x, k, c in rows:
        if (x, k) in cur: par[find(c)] = find(cur[(x, k)])
        else: cur[(x, k)] = c
    joined = 0
    for d in range(1, D + 1):
        bit = (ts >> (d - 1)) & 1; nxt = {}
        for (x, k), c in cur.items():
            if bit: x += P3[k]
            if x & 1: x = 3 * x + 1; k += 1
            x >>= 1
            o = nxt.get((x, k))
            if o is None: nxt[(x, k)] = c
            else:
                a, b = find(c), find(o)
                if a != b: par[a] = b
        cur = nxt
        if find(0) == find(1): joined = d; break
    res.append(joined); fh.write('%d\t%d\n' % (ts, joined)); fh.flush()
closed = sorted(r for r in res if r)
print('samples %d, joined by depth %d: %d, still open: %d' % (N, D, len(closed), N - len(closed)))
for d in list(range(15, D + 1, 5)):
    print('d=%3d open share %.4f' % (d, 1 - sum(1 for r in closed if r <= d) / N))
if closed: print('median join depth %d, deepest join %d' % (closed[len(closed) // 2], closed[-1]))
