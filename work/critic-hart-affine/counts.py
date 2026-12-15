#!/usr/bin/env python3
"""Directed disagreement counts D10, D01 of g(P(n)) vs g(Q(n)) per octave X <= n < 2X, in labels where both
colours genuinely occur (labels.py). Compares with the order claimed in n-66b66b0cfd:
   slope ratio a power of 2 times a power of 3 ("A = B"):  D(X) ~ 0.5140 * H(h,c) * rho(1-rho) * X / sqrt(log2 X)
   otherwise ("A != B"):                                   D(X) ~ rho(1-rho) * X
Prints R = D * sqrt(log2 X) / (X rho(1-rho)) for the first kind and S = D / (X rho(1-rho)) for the second.
Usage: counts.py LABEL log2LIM jmax
"""
import sys, math
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import labels

name = sys.argv[1]; LIM = 1 << int(sys.argv[2]); jmax = int(sys.argv[3])
T, g, tab, d = labels.make(name, LIM)
rho = sum(tab[1:LIM]) / (LIM - 1)
q = rho * (1 - rho)
off = abs(d)   # in world d the adjacent pair is (m, m+|d|)  (control 12)
pairs = [
    ("adjacent (n, n+%d)" % off, (1, 0), (1, off), "AB"),
    ("(3n+2, 81n+44)*%d" % off, (3, 2 * off), (81, 44 * off), "AB"),
    ("(19683n+2021, 19683n+2024)*%d" % off, (19683, 2021 * off), (19683, 2024 * off), "AB"),
    ("(5n+1, 7n+3)*%d" % off, (5, 1 * off), (7, 3 * off), "A!=B"),
    ("(n+1, 5n+2)*%d" % off, (1, 1 * off), (5, 2 * off), "A!=B"),
    ("(n+1, 3n+3)*%d  [bc=ad]" % off, (1, 1 * off), (3, 3 * off), "AB"),
]
print("label %s  rho=%.5f  rho(1-rho)=%.5f  table below 2^%s" % (name, rho, q, sys.argv[2]))
for title, (a, b), (c, dd), kind in pairs:
    print(title, "kind", kind)
    for j in range(10, jmax + 1, 2):
        X = 1 << j
        d10 = d01 = 0
        for n in range(X, 2 * X):
            u = g(a * n + b); v = g(c * n + dd)
            if u != v:
                if u: d10 += 1
                else: d01 += 1
        if kind == "AB":
            print("  X=2^%d D10=%d D01=%d  R10=%.4f R01=%.4f" % (j, d10, d01, d10 * math.sqrt(j) / (X * q), d01 * math.sqrt(j) / (X * q)))
        else:
            print("  X=2^%d D10=%d D01=%d  S10=%.4f S01=%.4f" % (j, d10, d01, d10 / (X * q), d01 / (X * q)))
