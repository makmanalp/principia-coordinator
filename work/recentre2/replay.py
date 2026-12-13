#!/usr/bin/env python3
"""Independent stdlib replay (Python big integers) of mycheck leaves: for each sampled leaf (r, d), push every start label
a + 3^k m along m = r mod 2^d bit by bit (bit 1: a += 3^k; then one shortcut step), merge identical labels' components,
and check that the two arm components (0 and 1) are joined at depth d and NOT at depth d-1 (the parent was open).
Usage: python3 -I replay.py labels.txt leaves.txt N_RANDOM SEED   (also replays every leaf of depth >= 20)"""
import sys, random
lab, lv, nr, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
f = open(lab); n, nc = map(int, f.readline().split())
L0 = [tuple(map(int, l.split())) for l in f]; assert len(L0) == n
leaves = [tuple(map(int, l.split())) for l in open(lv)]
rnd = random.Random(seed); S = sorted(set([x for x in leaves if x[1] >= 20] + rnd.sample(leaves, min(nr, len(leaves)))), key=lambda x: -x[1])
def joined_at(r, d):
    par = list(range(nc))
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    cur = {}
    for a, k, c in L0:
        o = cur.get((a, k))
        if o is None: cur[(a, k)] = c
        else: par[find(o)] = find(c)
    res = []
    for i in range(d):
        bit = (r >> i) & 1; nx = {}
        for (a, k), c in cur.items():
            if bit: a += 3**k
            if a & 1: a = 3 * a + 1; k += 1
            a >>= 1
            o = nx.get((a, k))
            if o is None: nx[(a, k)] = c
            else: par[find(o)] = find(c)
        cur = nx; res.append(find(0) == find(1))
    return res
bad = 0
for r, d in S:
    j = joined_at(r, d)
    ok = j[-1] and not any(j[:-1])
    bad += not ok
    print(r, d, 'ok' if ok else 'FAIL %s' % j, flush=True)
print('replayed %d leaves, failures %d' % (len(S), bad))
