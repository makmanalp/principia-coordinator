"""Brute-force cross-check of tables.c at small TOP: full tables at every level, exact rational values."""
import sys
from fractions import Fraction as F
TOP = int(sys.argv[1]); SLACK = 5
V = {1: {v: [F(1)] for v in (1, 2)}}
for j in range(1, TOP):
    M = 3 ** (j + 1); nxt = {}
    for v in range(1, M):
        if v % 3 == 0: continue
        best = None
        for d in range(1, 3 * j + 2 + SLACK):
            x = pow(2, d, M) * v % M
            if x % 3 != 1 or x % 9 == 1: continue
            cand = [F(3, 2 ** d) * t for t in V[j][(x - 1) // 3]]
            best = cand if best is None else [max(a, b) for a, b in zip(best, cand)]
        nxt[v] = sorted(best + [F(1)], reverse=True)
    V[j + 1] = nxt
D, G, ng, ngall = set(), set(), 0, 0
maxden = 0
for v, lst in V[TOP].items():
    p = list(lst); p.remove(F(1))
    q = list(V[TOP - 1][v % 3 ** (TOP - 1)]); q.remove(F(1)); q.append(F(0))
    ints = [(q[k], p[k]) for k in range(TOP - 1) if q[k] < p[k]]
    D.add(ints[0][1]); maxden = max(maxden, ints[0][1].denominator.bit_length() - 1)
    for (qa, pa), (qb, pb) in zip(ints, ints[1:]):
        ngall += 1
        if pb < qa:
            ng += 1; G.add((pb, qa))
            maxden = max(maxden, pb.denominator.bit_length() - 1, qa.denominator.bit_length() - 1)
print(f"TOP {TOP}: upper groups {len(D)}, gap groups {len(G)}, gaps nonempty {ng}, all pairs {ngall}, max den exp {maxden}, residues {len(V[TOP])}")
