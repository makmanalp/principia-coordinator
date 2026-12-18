#!/usr/bin/env python3
"""Dingus131: do the two arms MERGE on the class (no Below needed)?  For each cell 19..95 and the first members,
find the least clocks (i, j) with T^i(B) = T^j(9B-1), i <= h+4+LIM.  Python stdlib."""
import sys
from split import setup, T, Tn, K, t
def first_meet(B, lim):
    a = B; seen = {}
    for i in range(lim):
        seen.setdefault(a, i); a = T(a)
    b = 9 * B - 1
    for j in range(lim):
        if b in seen: return seen[b], j, b
        b = T(b)
    return None
LIM = int(sys.argv[1]) if len(sys.argv) > 1 else 400
for h in range(19, 96):
    c = setup(h); res = []
    for n in range(6):
        w = c['w0'] + c['step'] * n; B = c['Bof'](w)
        r = first_meet(B, h + 4 + LIM)
        res.append(None if r is None else (r[0] - (h + 4), r[1] - (h + 4), K * r[2] <= B))
    print(h, res)
