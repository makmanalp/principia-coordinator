"""3x+1: 2-adic valuation (mod 2^64) of Delta(l,d) on lines p/q, from a dtab table. '-' = exactly 0 (float and residue)."""
import sys
from collections import defaultdict
path, J = sys.argv[1], int(sys.argv[2])
tab = defaultdict(float); res = defaultdict(int)
for line in open(path):
    N, m, c, v, r = line.split()
    tab[(int(N), int(m))] += float(v); res[(int(N), int(m))] = (res[(int(N), int(m))] + int(r, 16)) % 2**64
def v2(r):
    if r == 0: return 64
    return (r & -r).bit_length() - 1
for (p, q) in [(5, 3), (7, 4), (8, 5), (9, 5), (11, 6), (12, 7), (13, 7)]:
    print(f"p/q={p}/{q}: rows d, cols l=1..; entry v2(Delta) [sign]")
    for d in range(-2, 12):
        cells = []
        for l in range(1, J // q + 1):
            N, m = q * l, p * l - d
            if N + q > J or m < 1: cells.append("   ."); continue
            f = tab[(N + q, m + 2 * q)] - tab[(N, m)]
            r = (res[(N + q, m + 2 * q)] - res[(N, m)]) % 2**64
            if r == 0 and abs(f) < 1e-15: cells.append("   -")
            else: cells.append(f"{v2(r):3d}{'+' if f > 0 else '-'}")
        if any(c.strip() not in ('.', '-') for c in cells): print(f"  d={d:3d}: " + " ".join(cells))
