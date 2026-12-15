#!/usr/bin/env python3
"""One-sided changes per octave in each world, label g(n) = [n shares the fate of 1].
Pairs: literal adjacent (m, m+1) and transported adjacent (m, m+d). D10 = #{g(P)=1, g(Q)=0}, D01 the reverse.
Also the label 'visits 5' under 3x+1 (control 13). Natural tests for a 'one-sided comparison on a tail forces a constant label' claim."""
import sys
sys.path.insert(0, '.')
from sweep import World, step, WORLDS
def counts(g, lo, hi, off):
    d10 = d01 = 0
    for m in range(lo, hi):
        a, b = g(m), g(m+off)
        if a and not b: d10 += 1
        elif b and not a: d01 += 1
    return d10, d01
print("world | rho on [2^15,2^16) | (m,m+1): D10/D01 at 2^13, 2^15 | (m,m+|d|): D10/D01 at 2^13, 2^15")
for q, d in WORLDS:
    W = World(q, d); f1 = W.fate(1)[0]
    memo = {}
    def g(n):
        if n not in memo: memo[n] = (W.fate(n)[0] == f1)
        return memo[n]
    rho = sum(g(n) for n in range(1 << 15, 1 << 16))/(1 << 15)
    r = [counts(g, 1 << j, 1 << (j+1), o) for o in (1, abs(d)) for j in (13, 15)]
    print(f"{q}x{d:+d} | {rho:.4f} | {r[0][0]}/{r[0][1]}, {r[1][0]}/{r[1][1]} | {r[2][0]}/{r[2][1]}, {r[3][0]}/{r[3][1]}")
W = World(3, 1)
def v5(n):
    x = n
    while x != 1:
        if x == 5: return True
        x = step(x, 3, 1)
    return False
memo5 = {}
g5 = lambda n: memo5.setdefault(n, v5(n))
r = [counts(g5, 1 << j, 1 << (j+1), 1) for j in (13, 15, 17)]
print("3x+1, label visits 5 | (m,m+1): D10/D01 at 2^13, 2^15, 2^17:", ", ".join(f"{a}/{b}" for a, b in r))
