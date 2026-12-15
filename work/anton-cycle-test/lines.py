"""Differences Delta(l,d) = D(N+q, m+2q) - D(N, m), N=q*l, m=p*l-d, from a dtab table, per endpoint class.
usage: lines.py table.tsv J p q dmin dmax [classes]"""
import sys
from collections import defaultdict
path, J, p, q, dmin, dmax = sys.argv[1], *map(int, sys.argv[2:7])
tab = defaultdict(float); res = defaultdict(int)
for line in open(path):
    N, m, c, v, r = line.split()
    tab[(int(N), int(m), int(c))] += float(v); res[(int(N), int(m), int(c))] = int(r, 16)
classes = sorted({k[2] for k in tab})
def Dv(N, m, cs): return sum(tab.get((N, m, c), 0.0) for c in cs)
def Dr(N, m, cs): return sum(res.get((N, m, c), 0) for c in cs) % 2**64
for dd in range(dmin, dmax + 1):
    rows = []
    for l in range(1, J // q + 1):
        N, m = q * l, p * l - dd
        if N + q > J or m < 1: continue
        parts = {c: Dv(N + q, m + 2 * q, [c]) - Dv(N, m, [c]) for c in classes}
        tot = sum(parts.values())
        rtot = (Dr(N + q, m + 2 * q, classes) - Dr(N, m, classes)) % 2**64
        rows.append(f"l={l}(N={N},m={m}): tot={tot:+.12g} [{' '.join(f'c{c}:{parts[c]:+.4g}' for c in classes if abs(parts[c])>0)}] res={rtot:016x}")
    if rows:
        print(f"p/q={p}/{q} d={dd}"); print("   " + "\n   ".join(rows))
