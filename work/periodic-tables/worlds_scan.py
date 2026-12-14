#!/usr/bin/env python3
"""Scan 3x+d worlds, d odd, 3 !| d, |d| <= DMAX: unit cycles reached from positive starts n <= max(2000, 30|d|).
Class of a unit cycle: B (q/l = 1/2), U (q/l > 0.609090, the floor of CONTROLS row 21 applies), M (anything else).
Prints the worlds whose unit cycle is unique ("Collatz-like in count") and a census by class pattern.
Computed for the stated start range only; a cycle whose basin misses that range is not seen. Stdlib, exact integers."""
import sys
from math import gcd
from collections import Counter
DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 499
def world(d):
    N = max(2000, 30 * abs(d)); memo = {}; cyc = {}
    for n in range(1, N + 1):
        if gcd(n, abs(d)) != 1: continue
        path = []; seen = set(); x = n
        while x not in memo and x not in seen:
            seen.add(x); path.append(x); x = x // 2 if x % 2 == 0 else (3 * x + d) // 2
        if x in memo: m = memo[x]
        else:
            loop = path[path.index(x):]; m = min(loop, key=abs)
            cyc[m] = (len(loop), sum(1 for y in loop if y % 2))
        for y in path: memo[y] = m
    return cyc
def cls(l, q): return 'B' if 2 * q == l else ('U' if q / l > 0.609090 else 'M')
pat = Counter(); uniq = []
for d in range(-DMAX, DMAX + 1):
    if d % 2 == 0 or d % 3 == 0: continue
    c = world(d); ks = ''.join(sorted(set(cls(*v) for v in c.values())))
    pat[('d<0' if d < 0 else 'd>0', ks)] += 1
    if len(c) == 1:
        (m, (l, q)), = c.items(); uniq.append((d, m, l, q, cls(l, q)))
print("census of worlds by sign and classes of unit cycles present:")
for k, v in sorted(pat.items()): print(f"  {k[0]}  {k[1] or '(none found)':6s} {v}")
print(f"worlds with exactly one unit cycle in range: {len(uniq)}")
print("d\tcycle_min\tl\tq\tq/l\tclass")
for d, m, l, q, k in uniq: print(f"{d}\t{m}\t{l}\t{q}\t{q / l:.4f}\t{k}")
