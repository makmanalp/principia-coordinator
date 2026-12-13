#!/usr/bin/env python3
"""Independent stdlib replay (Python big integers) of ALL leaves of a mycheck run, as one depth-first walk over the leaf trie.
Start labels a + 3^k m with component c (labels9.py format; arms are components 0 and 1).  At each tree node m = r mod 2^d the
labels of the child with bit b are: a += b 3^k, then one shortcut step (a odd: a = 3a+1, k += 1; a //= 2); identical labels
merge their components.  Checks: (i) the leaves tile the subtree of PREFIX (every internal node has both children, no leaf
below a leaf, no duplicate); (ii) at every leaf the arm components are joined; (iii) at its parent they are not (minimal).
Usage: python3 -I replay_all.py labels.txt leaves.txt [PREFIX_BITS PREFIX_VALUE]  (e.g. 1 0 = the half m even)"""
import sys
sys.setrecursionlimit(10000)
lab, lv = sys.argv[1], sys.argv[2]
pb, pv = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 0)
f = open(lab); n, nc = map(int, f.readline().split())
L0 = {}
for l in f:
    a, k, c = map(int, l.split()); assert (a, k) not in L0; L0[(a, k)] = c
assert len(L0) == n
leaves = set()
for l in open(lv):
    r, d = map(int, l.split()); r &= (1 << d) - 1; assert (r, d) not in leaves; leaves.add((r, d))
pref = {(r & ((1 << j) - 1), j) for r, d in leaves for j in range(d)}   # proper prefixes of leaves = internal nodes
mine = {(r, d) for r, d in leaves if d >= pb and r & ((1 << pb) - 1) == pv or d < pb and pv & ((1 << d) - 1) == r}
stat = {'leaves': 0, 'internal': 0, 'bad': 0}
def child(cur, bit):
    nx = {}; uf = {}
    def find(x):
        while uf.get(x, x) != x: x = uf[x]
        return x
    for (a, k), c in cur.items():
        if bit: a += 3**k
        if a & 1: a = 3 * a + 1; k += 1
        a >>= 1
        o = nx.get((a, k))
        if o is None: nx[(a, k)] = c
        elif o != c:
            x, y = find(o), find(c)
            if x != y: uf[x] = y
    if uf:
        for key in nx: nx[key] = find(nx[key])
    return nx, find
def walk(cur, r, d, lo, hi):
    isleaf = (r, d) in leaves
    if lo == hi:
        if not isleaf: stat['bad'] += 1; print('FAIL joined at non-leaf', r, d)
        else: stat['leaves'] += 1
        return
    if isleaf: stat['bad'] += 1; print('FAIL leaf not joined', r, d); return
    if (r, d) not in pref: stat['bad'] += 1; print('FAIL gap (open, no leaf below)', r, d); return
    stat['internal'] += 1
    for bit in (0, 1):
        if d < pb and bit != (pv >> d) & 1: continue
        nx, find = child(cur, bit)
        walk(nx, r | (bit << d), d + 1, find(lo), find(hi))
walk(L0, 0, 0, 0, 1)
print('prefix %d/%d: leaves replayed %d of %d in this part, internal nodes %d, failures %d' % (pv, pb, stat['leaves'], len(mine), stat['internal'], stat['bad']))
