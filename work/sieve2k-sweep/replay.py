#!/usr/bin/env python3
"""Independent integer replay of a forest certificate (Dingus33, own code, stdlib, plain Python integers; no C, no label file).
Usage: python3 -I replay.py A S POOL WIT [OUT.used.tsv] [--maxbits n] [--classes FILE]
Rebuilds vertices and helper edges from the pool (Fit re-checked for (A, S)), then for every leaf "L res d" with hops "C u v":
  1. chain shape: label 0 = T(B); comp(u_1) = comp(label 0); comp(v_i) = comp(u_{i+1}); comp(v_m) = comp(T(9B-1));
     every "same component" claim is replaced by an explicit path of helpers (edges T(f) -- T(9f-1)) in a BFS tree;
  2. every hop: the affine vertices u, v become the SAME form after d shortcut steps on t = res mod 2^d;
  3. actual orbits, for t = res + 2^d s, s in {0, 1, 2, 12345}: the shortcut orbits of B(t), of every helper value f(t) and
     of 9 f(t) - 1 pass through their vertex values after v2(slope) steps, and the two values of each hop meet d steps later.
Then: the leaves tile the sieve classes (or all t) exactly.  Writes the used helpers with receipts."""
import sys, os
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import *
A, S, poolf, witf = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
outf = sys.argv[5] if len(sys.argv) > 5 and not sys.argv[5].startswith('--') else None
maxbits = int(sys.argv[sys.argv.index('--maxbits') + 1]) if '--maxbits' in sys.argv else None
clsf = sys.argv[sys.argv.index('--classes') + 1] if '--classes' in sys.argv else None
cat = catalogue()
def sc(n): return (3 * n + 1) // 2 if n & 1 else n // 2
def v2(n): return (n & -n).bit_length() - 1
keep = {}
for X, Y, cls, rec in read_pool(poolf):
    assert cls in cat
    if fit(A, S, X, Y, cls): continue
    if maxbits and (T(X, Y)[0] >= 2**maxbits or T(9 * X - 1, 9 * Y)[0] >= 2**maxbits): continue
    keep.setdefault((X, Y), (cls, rec))
L, nc, idx = labels(A, S, list(keep))
R1 = next(i for i, x in enumerate(L) if x[2] == 1)
assert L[0][:2] == T(A, S) and L[R1][:2] == T(9 * A - 1, 9 * S)
adj = {}
for (X, Y) in keep:
    a, b = idx[T(X, Y)], idx[T(9 * X - 1, 9 * Y)]
    adj.setdefault(a, []).append((b, (X, Y))); adj.setdefault(b, []).append((a, (X, Y)))
parent = {}                                   # BFS tree per component, built on demand
def tree(root):
    if root in parent: return
    parent[root] = None; q = [root]
    for x in q:
        for y, h in adj.get(x, []):
            if y not in parent: parent[y] = (x, h); q.append(y)
roots = {}                                    # comp -> BFS root
def path(u, v):
    """helpers on the tree path u .. v (asserts same component)"""
    c = L[u][2]; assert L[v][2] == c, 'labels not in one helper component'
    r = roots.setdefault(c, u); tree(r)
    def up(x):
        out = []
        while parent[x] is not None: out.append((x, parent[x][1])); x = parent[x][0]
        assert x == r; return out
    pu, pv = up(u), up(v)
    while pu and pv and pu[-1] == pv[-1]: pu.pop(); pv.pop()
    return [h for x, h in pu] + [h for x, h in pv]
used = {}; nleaf = nhop = 0; leaves = []; maxchain = 0; SAMP = (0, 1, 2, 12345)
def close(leaf, ch):
    global nleaf, nhop, maxchain
    res, d = leaf; nleaf += 1; nhop += len(ch); maxchain = max(maxchain, len(ch)); leaves.append((res, d))
    assert 0 <= res < 2**d and ch
    cur = 0; hs = []
    for u, v in ch:
        hs += path(cur, u)
        assert iterate(L[u][0], L[u][1], res, d) == iterate(L[v][0], L[v][1], res, d), ('hop forms differ', res, d, u, v)
        for s in SAMP:
            t = res + (s << d); x = L[u][0] + 3**L[u][1] * t; y = L[v][0] + 3**L[v][1] * t
            for _ in range(d): x, y = sc(x), sc(y)
            assert x == y, ('hop orbits differ', res, d, u, v, s)
        cur = v
    hs += path(cur, R1)
    for h in hs:
        if h in used: continue
        used[h] = keep[h]; X, Y = h
        for s in SAMP + (res, res + (1 << d)):       # orbit of f(t) and 9f(t)-1 reach the two vertex values
            for c0, c1 in ((X, Y), (9 * X - 1, 9 * Y)):
                n = c0 + c1 * s
                for _ in range(v2(c1)): n = sc(n)
                a, k = T(c0, c1); assert n == a + 3**k * s and (a, k) in idx
    for s in SAMP:                                   # the arms
        t = res + (s << d)
        for c0, c1, lab in ((A, S, 0), (9 * A - 1, 9 * S, R1)):
            n = c0 + c1 * t
            for _ in range(v2(c1)): n = sc(n)
            assert n == L[lab][0] + 3**L[lab][1] * t
cur = None; ch = []
for l in open(witf):
    w = l.split()
    if w[0] == 'L':
        if cur: close(cur, ch)
        cur = (int(w[1]), int(w[2])); ch = []
    else: ch.append((int(w[1]), int(w[2])))
if cur: close(cur, ch)
mass = sum(Fraction(1, 2**d) for r, d in leaves)
if clsf:
    C = [tuple(map(int, l.split())) for l in open(clsf) if not l.startswith('#')]
    want = sum(Fraction(1, 2**b) for r, b in C)
    for r, b in C:                                   # every sieve class is covered: leaves above it, or leaves inside tiling it
        if any(d <= b and (r - rr) % 2**d == 0 for rr, d in leaves): continue
        assert sum(Fraction(1, 2**(d - b)) for rr, d in leaves if d > b and (rr - r) % 2**b == 0) == 1, ('class not tiled', r, b)
    cover = 'every one of the %d sieve classes (mass %s) is tiled by leaves' % (len(C), float(want))
else:
    assert mass == 1; cover = 'leaf masses sum to exactly 1'
dd = sorted(set(d for r, d in leaves)); seen = {e: set() for e in dd}
for r, d in sorted(leaves, key=lambda z: z[1]):      # leaves pairwise disjoint (no leaf inside or equal to another)
    for e in dd:
        if e > d: break
        assert r % 2**e not in seen[e], ('leaves overlap', r, d)
    seen[d].add(r)
kinds = {}
for h, (cls, rec) in used.items(): kinds[rec[0]] = kinds.get(rec[0], 0) + 1
print('REPLAY OK: leaves %d hops %d (longest chain %d) helpers used %d %s; %s; leaves pairwise disjoint; max depth %d' % (
    nleaf, nhop, maxchain, len(used), kinds, cover, max(d for r, d in leaves)))
if outf:
    with open(outf, 'w') as f:
        f.write('# used helpers f(t) = X + Y t for B(t) = %d + %d t; Fit re-checked; columns X Y class_x class_y class_start receipt(kind:book_or_gate:index:a:m)\n' % (A, S))
        for (X, Y), (cls, rec) in sorted(used.items()): f.write('%d\t%d\t%d\t%d\t%d\t%s\n' % (X, Y, cls[0], cls[1], cls[2], rec))
