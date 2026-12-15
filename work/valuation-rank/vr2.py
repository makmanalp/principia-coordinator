#!/usr/bin/env python3
"""Addenda to vr.py (same conventions): T3b which negative cycle -(3^q-1) enters; T4b exact reduction to 3^A-1;
T5b binary predicate 'reaches 1' in the worlds (cross-check against the audit n-fc3faebc0f table)."""
from vr import T, v2, NEG, cyc_label
def t3b():
    row = []
    for q in list(range(1, 25)) + [40, 200]:
        x = -(3**q - 1); t = 0
        while x not in NEG: x = T(x); t += 1
        row.append("%d:%s@%d" % (q, NEG[x], t))
    print("T3b cycle entered by -(3^q-1) and the time: " + " ".join(row))
def t4b():
    for q in (1, 2, 40):
        hits = []; 
        for s in range(150, 201):
            u = (4**s-1)//3
            if u % 3 == 0: continue
            x = 3**(q+1)*u + 1; A = None; nmax = 0
            for _ in range(2*s+5):
                y = x + 1; a = 0
                while y % 3 == 0: y //= 3; a += 1
                if y == 1 and a > 2*s - 3: A = a; break
                if x % 2: nmax = max(nmax, v2(x+1))
                x = T(x)
            hits.append((s, A, nmax))
        print("T4b q=%d: orbit of V(u_s) meets 3^A-1 with A-2s = %s, longest run of odd steps N-2s = %s (s=150..200, %d values)" % (
            q, sorted(set(h[1]-2*h[0] for h in hits if h[1])), sorted(set(h[2]-2*h[0] for h in hits)), len(hits)))
def t5b(X=30000):
    for d in (5, -1):
        cache = {}; cycles = set()
        us = [u for u in range(1, X, 2) if u % 3 != 0]
        for band in ((1,), (1, 2, 3, 4), (10, 11, 12, 13, 14, 15, 16, 17)):
            bad = 0; first = None
            for u in us:
                pu = cyc_label(u, d, cache, cycles) == 1
                if all((cyc_label(3**(q+1)*u + d, d, cache, cycles) == 1) != pu for q in band):
                    bad += 1
                    if first is None: first = u
            print("T5b d=%2d band q=%s..%s, predicate 'reaches 1': opposite to the whole band at share %.3f, first u=%s" % (d, band[0], band[-1], bad/len(us), first))
if __name__ == "__main__":
    t3b(); t4b(); t5b()
