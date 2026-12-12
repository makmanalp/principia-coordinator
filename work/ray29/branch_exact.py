#!/usr/bin/env python3
"""Follow one 2-adic branch t -> t* (X(t*) = TARGET) to depth D with every label of a fixed list, exact integers,
own union-find (same rule as mycheck.c: equal forms are joined).  Reports the depth at which the arms join, or that they
are apart at depth D, with the 3-exponents of the labels sitting on the lower arm's cycle value.
Usage: python3 -I branch_exact.py LABELS TARGET D"""
import sys
labels, target, D = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
M = 2**(D + 2); ts = (target - 1426592066453) * pow(3**25, -1, M) % M
rows = [tuple(map(int, l.split())) for l in open(labels)][1:]
ncomp = max(r[2] for r in rows) + 1; par = list(range(ncomp))
def find(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
cur = {}
for x, k, c in rows:
    if (x, k) in cur: par[find(c)] = find(cur[(x, k)])
    else: cur[(x, k)] = c
joined = None; last_merge = 0
for d in range(1, D + 1):
    bit = (ts >> (d - 1)) & 1; nxt = {}
    for (x, k), c in cur.items():
        x += bit * 3**k
        if x & 1: x = 3 * x + 1; k += 1
        x >>= 1
        if (x, k) in nxt:
            a, b = find(c), find(nxt[(x, k)])
            if a != b: par[a] = b; last_merge = d
        else: nxt[(x, k)] = c
    cur = nxt
    if find(0) == find(1): joined = d; break
print('target X = %d: %s; labels alive %d; last merge of two components at depth %d' % (target, ('arms joined at depth %d' % joined) if joined else 'arms apart at depth %d' % D, len(cur), last_merge))
if not joined:
    # exact 2-adic value of each surviving form at the point: form x + 3^k s with s* = (t* - (t* mod 2^D)) / 2^D
    from fractions import Fraction as Fr
    tq = Fr(target - 1426592066453, 3**25); sq = (tq - ts % 2**D) / 2**D
    from collections import Counter
    info = Counter()
    for (x, k), c in cur.items():
        v = x + 3**k * sq
        side = 'lower' if find(c) == find(0) else ('upper' if find(c) == find(1) else 'other')
        info[(str(v), side, k)] += 1
    vals = Counter()
    for (v, side, k), n in info.items(): vals[(v, side)] += n
    print('values at the 2-adic point by component:', sorted(vals.items()))
    print('3-exponents k of the forms with value %d: lower %s upper %s other %s' % (target,
        sorted(k for (v, s, k) in info if v == str(target) and s == 'lower'), sorted(k for (v, s, k) in info if v == str(target) and s == 'upper'),
        sorted(k for (v, s, k) in info if v == str(target) and s == 'other')[:12]))
