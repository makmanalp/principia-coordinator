#!/usr/bin/env python3
"""(1)+(2): the Transition part of Shield as rays indexed by (seed, word).
Usage: python3 -I shield.py LEAN_DIR [maxdepth]
Transition b c  <=>  c%576=82 and (b,c) = (x+y*t, gc+gs*t) for a Registered form (x,y) and a receipt gate (gc,gs)
of its book (Row314ConditionalInterior.Transition).  A ray (a,s) = {a+s*t : t>=0}."""
import sys
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
D = sys.argv[1]; MAXD = int(sys.argv[2]) if len(sys.argv) > 2 else 12
img = direct_images(D); reg = registered(D); books = interior_books(D)
assert len(img) == 44 and len(reg) == 71
print('## seeds: DirectImages rays  index const slope slope-factored  u mod 729  u mod 4 [B=82+576u]')
for i, (a, s) in sorted(img.items()):
    assert a % 576 == 82 and s % 576 == 0
    u = (a - 82) // 576
    print(i, a, s, fac(s), u % 729 if s % (576*729) == 0 else '-', u % 4)
# the edges of the Transition correspondence
edges = []            # (k, x, y, gi, gc, gs) with the target able to be 82 mod 576
tot = 0
for k, (n, x, y, b) in enumerate(reg):
    for gi, (gc, gs, clk, flag) in enumerate(books[b]):
        tot += 1
        if (82 - gc) % gcd(gs, 576) == 0: edges.append((k, x, y, gi, gc, gs))
print('## Transition: 71 registered sources, source slopes', sorted(Counter(fac(y) for _, _, y, _ in reg).items()))
print('## receipts', tot, 'of which can be 82 mod 576:', len(edges))
mu = Counter()
for k, x, y, gi, gc, gs in edges:
    m = Fr(gs, y); mu[(v(gs, 2) - v(y, 2), v(gs, 3) - v(y, 3))] += 1
    assert m.numerator * m.denominator == 2**v(m.numerator*m.denominator, 2) * 3**v(m.numerator*m.denominator, 3)
print('## multiplier gs/y = 2^a 3^b, histogram of (a,b):', sorted(mu.items()))
def step(ray):
    """all Transition images of a ray, as rays, with the edge label"""
    a, s = ray; out = []
    for k, x, y, gi, gc, gs in edges:
        r = crt_sub(a, s, x, y)
        if r is None: continue
        a2, l = r; t0, p = (a2 - x) // y, l // y          # b = x + y*(t0+p*n)
        c0, cs = gc + gs * t0, gs * p
        # impose c = 82 mod 576
        r2 = crt_sub(c0, cs, 82, 576)
        if r2 is None: continue
        out.append(((k, gi), r2, (a2, l)))
    return out
def norm(ray): a, s = ray; return (a % s, s)
# closure from the 44 direct seeds; a class (a mod s, s) keeps its smallest start
seen = {}; front = []
for i, ray in sorted(img.items()):
    seen[norm(ray)] = (ray[0], (i, ())); front.append((ray, (i, ())))
print('## closure of the 44 direct seeds under Transition (rays up to containment in an equal-slope ray)')
alls = {norm(r): r for r in img.values()}
for d in range(1, MAXD + 1):
    nxt = []
    for ray, (i, w) in front:
        for lab, r2, src in step(ray):
            key = norm(r2)
            if key in seen and seen[key][0] <= r2[0]: continue
            # contained in a coarser known ray?
            seen[key] = (r2[0], (i, w + (lab,))); nxt.append((r2, (i, w + (lab,))))
    front = nxt
    if not front: print('depth', d, ': no new rays; closure finite'); break
    sl = Counter((v(r[1], 2), v(r[1], 3)) for r, _ in front)
    print('depth', d, 'new rays', len(front), 'v2 range', min(k[0] for k in sl), max(k[0] for k in sl),
          'v3 range', min(k[1] for k in sl), max(k[1] for k in sl), 'seeds alive', sorted({w[0] for _, w in front}))
print('## total ray classes', len(seen), ' density of union <= sum 1/slope =', float(sum(Fr(1, k[1]) for k in seen)),
      ' direct seeds alone', float(sum(Fr(1, s) for a, s in img.values())))
import json
json.dump([[k[0], k[1], val[0], val[1][0], [list(x) for x in val[1][1]]] for k, val in sorted(seen.items(), key=lambda z: (len(z[1][1][1]), z[0][1], z[0][0]))],
          open('shield_direct_closure.json', 'w'))
