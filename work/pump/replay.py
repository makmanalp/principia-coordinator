#!/usr/bin/env python3
"""Exact-integer replay of pump families on real callers B = 82 mod 576.  Usage: python3 -I replay.py families_L14.tsv [maxfam]
merge family: T^n B = T^n(9B-1) first at n = 6+|p|+m|w|+|e|.
relay family: orient 0: c = T^n B, T^n(9B-1) = 9c-1; orient 1: c = T^n(9B-1), T^n B = 9c-1; gate: c = 1 mod 9."""
import sys, os, random, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import T, cell, H1_FORCED
rnd = random.Random(82)
MS = (0, 1, 2, 3, 5, 8, 21, 60)
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1]) if not l.startswith('#')]
if len(sys.argv) > 2 and len(rows) > int(sys.argv[2]): rows = rnd.sample(rows, int(sys.argv[2]))
def tup(s): return () if s == '-' else tuple(map(int, s))
res = collections.Counter(); gate_by = collections.Counter(); bad = []
for f in rows:
    kind, p, w, e, orient, ow, gate = f[0], tup(f[2]), tup(f[3]), tup(f[4]), int(f[7]), int(f[10]), f[14]
    for m in MS:
        word = H1_FORCED + p + w * m + e; n = len(word)
        r, a, o = cell(word)
        for _ in range(2):
            t = rnd.randrange(1 << 80, 1 << 81)
            while (r + (t << n)) % 9 != 1: t += 1
            B = r + (t << n); assert B % 576 == 82
            x, y = B, 9 * B - 1; first = None
            for i in range(n):
                if x == y and first is None: first = i
                x, y = T(x), T(y)
            if kind == 'merge':
                ok = (x == y and first is None)
                res[('merge', ok)] += 1
                if not ok: bad.append((f, m))
            else:
                ident = (y == 9 * x - 1) if orient == 0 else (x == 9 * y - 1)
                c = x if orient == 0 else y
                res[('relay identity', ident)] += 1
                if not ident: bad.append((f, m))
                m0 = None if ow == 0 else -(-(2 if orient == 0 else 4) // ow)
                pred = gate == 'yes' if (m0 is not None and m >= m0) else None
                g = c % 9 == 1
                gate_by[('gate@centre=' + gate, 'm>=m0' if pred is not None else 'm<m0 or o_w=0', 'caller' if g else 'not caller')] += 1
                if pred is not None and pred != g: bad.append((f, m, 'gate'))
                if g: res[('relay c<B', c < B)] += 1
print('families replayed:', len(rows), ' m in', MS, ' two random ~%d-bit callers each' % 100)
for k in sorted(res, key=str): print('  ', k, res[k])
for k in sorted(gate_by): print('  ', k, gate_by[k])
print('failures:', len(bad)); [print('   ', b) for b in bad[:10]]
