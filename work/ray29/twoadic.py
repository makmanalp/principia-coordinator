#!/usr/bin/env python3
"""Exact 2-adic test of one branch for a fixed list.  At the 2-adic point t* with X(t*) = TARGET every label x + 3^k t
has a rational value with odd denominator; two labels can be joined at some depth on the branch t -> t* only if their
shortcut orbits at t* meet exactly.  We iterate T on exact rationals until a cycle and report which labels reach the
cycle of the lower arm.  Usage: python3 -I twoadic.py LABELS TARGET"""
import sys
from fractions import Fraction as Fr
from collections import Counter
labels, target = sys.argv[1], int(sys.argv[2])
ts = Fr(target - 1426592066453, 3**25)
def cyc(v, cap=20000):
    seen = {}; n = 0
    while v not in seen:
        seen[v] = n; n += 1
        if n > cap: return None, n
        v = (3 * v + 1) / 2 if v.numerator % 2 else v / 2
    start = seen[v]; c = [w for w, i in seen.items() if i >= start]
    return min(c), start
rows = [l.split() for l in open(labels)][1:]
res = Counter(); arm = {}; maxpre = 0; hit = []
for x, k, comp in rows:
    val = int(x) + 3**int(k) * ts
    c, pre = cyc(val)
    res[c] += 1; maxpre = max(maxpre, pre)
    if int(comp) in (0, 1): arm.setdefault(int(comp), set()).add(c)
    if c == target or (c is not None and c == cyc(Fr(target))[0]): hit.append((x, k, comp))
print('t* = %s; labels %d; longest pre-period %d; unresolved (cap) %d' % (ts, len(rows), maxpre, res[None]))
print('cycles reached (least element: number of labels):', sorted(((str(c), n) for c, n in res.items()), key=lambda z: -z[1])[:12])
print('lower-arm component (comp 0) cycles:', sorted(map(str, arm.get(0, []))), ' upper-arm component (comp 1) cycles:', sorted(map(str, arm.get(1, []))))
print('labels whose orbit at t* reaches the cycle of X(t*) = %d: %d %s' % (target, len(hit), hit[:5]))
