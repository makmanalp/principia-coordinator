#!/usr/bin/env python3 -I
"""Sharp lift lemma (paper proof in the note), exact-integer replay.
If a >= 71758, T^g(a) in {1,2}, T^g(9a-1) in {1,2}, with odd counts n >= 24 (arm a)
and n' >= 22 (arm 9a-1) over the first g steps, then for every w>0, with b=a+2^g w:
  T^g(b) = eps + 3^n w,  T^g(9b-1) = eps' + 3^(n'+2) w,  and the explicit witness
  (w, t=t'=g, k=n-24, k'=n'-22) satisfies every cap of Side, so Covered b.
We check the witness directly from the definition (not through the search)."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from covered import T, up, flip, D, covered

def run(x, g):
    n = 0
    for _ in range(g):
        n += x & 1; x = T(x)
    return x, n

def witness_ok(a, g, w):
    b = a + 2**g*w
    e, n = run(a, g); e2, n2 = run(9*a-1, g)
    if e not in (1, 2) or e2 not in (1, 2) or n < 24 or n2 < 22: return None
    k, k2 = n-24, n2-22
    y, _ = run(b, g); y2, _ = run(9*b-1, g)
    ok = (y == e + D*3**k*w) and (y2 == e2 + D*3**k2*w)
    ok &= all(up(3**i*w) < b for i in range(max(k, k2)))
    if e == 2: ok &= flip(3**k*w) < b
    if e2 == 2: ok &= flip(3**k2*w) < b
    return ok

random.seed(7)
tested = bad = skipped = 0
cands = [71758, 71759, 71760, 2**17+1, 2634022900, 5029406703604] + [random.randrange(71758, 10**9) for _ in range(400)] + [random.randrange(10**20, 10**24) for _ in range(100)]
for a in cands:
    A = B = 0; x = a
    while x != 1: x = T(x); A += 1
    x = 9*a-1
    while x != 1: x = T(x); B += 1
    for g in range(max(A, B)-1, max(A, B)+60):
        for w in (1, 2, 3, 9, 10**6+1):
            r = witness_ok(a, g, w)
            if r is None: skipped += 1; continue
            tested += 1; bad += (not r)
print("witness checks: tested=%d failed=%d (skipped %d where an odd count is below 24/22)" % (tested, bad, skipped))
# sharpness of a >= 71758: small centres where the same witness breaks a cap
ex = []
for a in range(1, 71758):
    A = B = 0; x = a
    while x != 1: x = T(x); A += 1
    x = 9*a-1
    while x != 1: x = T(x); B += 1
    g = max(A, B) + 60
    r = witness_ok(a, g, 1)
    if r is False: ex.append(a)
print("centres a < 71758 where the clock-g witness (g=max clock+60, w=1) breaks a cap: %d, largest %s" % (len(ex), ex[-1] if ex else None))
