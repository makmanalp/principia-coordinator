"""Summarise the census: per (S,K) the least world c_min, the gcd exponent
theta = log2(D/c_min)/log2(D) (largest gcd(D,R_w) as a power of D), and the heuristic floor
log2(D / #words) (#words = C(S-1,K-1) representatives with t_0 = 0; a random-residue model
predicts c_min ~ D/#words when D has a divisor of that size).
Usage: python3 -I summarize.py FILE..."""
import sys
from math import comb, log2

rows = []
for fn in sys.argv[1:]:
    for line in open(fn):
        p = line.split()
        if len(p) < 4 or not p[0].isdigit():
            continue
        S, K, D = int(p[0]), int(p[1]), int(p[2])
        c = None if p[3].startswith(">") else int(p[3])
        rows.append((S, K, D, c))
print("S K log2D c_min theta log2(D/#words)")
for S, K, D, c in sorted(rows):
    if c is None:
        continue
    th = log2(D / c) / log2(D)
    print(S, K, f"{log2(D):.1f}", c, f"{th:.3f}", f"{log2(D / comb(S - 1, K - 1)):.1f}")
