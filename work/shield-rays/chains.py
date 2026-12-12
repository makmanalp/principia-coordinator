#!/usr/bin/env python3
"""(2) Chains of Row314ConditionalInterior.Transition from ANY start: begin with the 71 full registered source rays
and iterate.  Prints, per depth, the number of ray classes and the 2- and 3-adic valuations of their slopes, and the
graph of (source form -> source form) links.  Usage: python3 -I chains.py LEAN_DIR [maxdepth]"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from collections import Counter, defaultdict
from common import *
D = sys.argv[1]; MAXD = int(sys.argv[2]) if len(sys.argv) > 2 else 12
reg = registered(D); books = interior_books(D)
edges = [(k, x, y, gi, gc, gs) for k, (n, x, y, b) in enumerate(reg) for gi, (gc, gs, clk, fl) in enumerate(books[b])
         if (82 - gc) % gcd(gs, 576) == 0]
print('82-mod-576 receipts:', len(edges), 'from sources', sorted({reg[e[0]][0] for e in edges}))
for k, x, y, gi, gc, gs in edges:
    assert Fr(gs, y) == Fr(9, 16)
    # c = (9/16) b + delta exactly
    delta = Fr(gc) - Fr(9, 16) * x
    assert gc % 576 == 82 and gs % 576 == 0, (gc, gs)   # every such receipt is 82 mod 576 for all t
print('all 44: c = 9b/16 + delta, target 82 mod 576 for every t; delta range',
      float(min(Fr(e[4]) - Fr(9, 16)*e[1] for e in edges)), float(max(Fr(e[4]) - Fr(9, 16)*e[1] for e in edges)))
print('targets c < b for all t >= 0:', all(gc < x and gs < y for k, x, y, gi, gc, gs in edges))
def step(ray):
    a, s = ray; out = []
    for k, x, y, gi, gc, gs in edges:
        r = crt_sub(a, s, x, y)
        if r is None: continue
        a2, l = r; t0, p = (a2 - x) // y, l // y
        out.append(((k, gi), (gc + gs * t0, gs * p)))
    return out
link = defaultdict(set)
front = [((x, y), (k,)) for k, (n, x, y, b) in enumerate(reg)]
for d in range(1, MAXD + 1):
    nxt = []; dead = 0
    for ray, w in front:
        for (k, gi), r2 in step(ray):
            if d == 1: pass
            nxt.append((r2, w + ((k, gi),)))
    if d >= 2:
        for r, w in front: link[w[-2][0] if len(w) > 2 else w[0]].add(w[-1][0])
    if not nxt:
        print('depth', d, ': no chain of', d, 'Transitions exists (from any b)'); break
    sl = Counter((v(r[1], 2), v(r[1], 3)) for r, _ in nxt)
    print('depth', d, 'ray classes', len(nxt), '(v2,v3) of slope:', sorted(sl.items()))
    front = nxt
if front and d == MAXD:
    r, w = front[0]
    print('witness chain word (source index, receipt index)...:', w[:1], w[1:6], 'final ray', r, fac(r[1]))
