#!/usr/bin/env python3
"""Supplement: large h / larger t replays and Z mod 9 coverage (Pandoro112)."""
import sys, random
sys.path.insert(0, sys.argv[1])
from replay import replay, P
rng = random.Random(7); zs = set(); n = ok = 0
for h in [142, 600, 1000, 2000]:
    for t in [0, 1, 10, 30]:
        a = 812 + 66*t; m = 3**(h+2); v0 = P*pow(2, -(a+120), m) % m
        for s in range(0, 12):
            v = v0 + m*s
            Z = (2**(a+120)*v - P)//m; zs.add(Z % 9)
            n += 1; ok += replay(h, t, v)
print(f"large-h/t replays: {ok}/{n} passed (h in 142,600,1000,2000; t in 0,1,10,30); Z mod 9 residues seen: {sorted(zs)}")
