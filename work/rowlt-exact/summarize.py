#!/usr/bin/env python3
"""Exact Shield-class mass covered by the leaves of single.c, per leaf type (M, S, X); shallowest S/X leaves.
Usage: python3 -I summarize.py LEAVES CLASSES LABELS_HC [show]   (Cannoli3, stdlib, exact fractions)"""
import sys
from fractions import Fraction as F
L, C, LAB = sys.argv[1:4]; show = int(sys.argv[4]) if len(sys.argv) > 4 else 8
cl = [tuple(map(int, l.split()[:2])) for l in open(C) if l.strip() and not l.startswith('#')]
H = {}
for l in open(LAB):
    if l.startswith('HELPER'): _, i, a, s = l.split()[:4]; H[int(i)] = (int(a), int(s))
tot = sum(F(1, 2**b) for c, b in cl); mass = {}; rows = []
for l in open(L):
    r, d, t, i = l.split(); r, d, i = int(r), int(d), int(i)
    for c, b in cl:
        if (r - c) % 2**min(d, b) == 0:
            mass[t] = mass.get(t, 0) + F(1, 2**max(d, b))
            if t != 'M': rows.append((max(d, b), d, r, c, b, t, i))
print('Shield mass (units of all n):', tot, '=', float(tot))
for t in 'MSX': print(' type %s covers %s of the Shield mass' % (t, float(mass.get(t, 0) / tot)))
rows.sort()
for m, d, r, c, b, t, i in rows[:show]:
    a, s = H[i]; print('  class n = %d mod 2^%d (leaf %d mod 2^%d in Shield class %d mod 2^%d) type %s helper %d: f(n) = %d + %d n' % ((r if d >= b else c) % 2**m, m, r, d, c, b, t, i, a, s))
