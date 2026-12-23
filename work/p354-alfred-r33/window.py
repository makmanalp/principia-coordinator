"""Pandoro354: part 33 sec 3-4 lemmas. (i) grid lemma: on any arc of s in {p,q} consecutive dates the mean of
2^{-u} is within 2/s + 1/K of C = 1/(2 ln 2); (ii) Y_j mod 2*3^n is fixed by (preceding n gaps, n+1 heights) inside
a rank arc, on every three-level cycle of every world (the world d is fixed); (iii) the alpha identity of sec 4."""
import sys, os, math
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cycles import find_cycles, analyse
C = 1 / (2 * math.log(2))
worst, cnt = -1.0, 0
for K in range(2, 301):
    for S in range(K + 1, 2 * K):
        if gcd(S, K) != 1:
            continue
        q = pow(S, -1, K); p = K - q
        u = [((i * S) % K) / K for i in range(K)]
        w = [2 ** (-x) for x in u]
        for s in {p, q}:
            for i in range(K):
                mean = sum(w[(i + t) % K] for t in range(s)) / s
                worst = max(worst, abs(mean - C) - (2 / s + 1 / K)); cnt += 1
print(f"(i) grid lemma: {cnt} arcs (K<=300, all S in (K,2K) coprime); max excess over bound = {worst:.4f} (<=0 passes)")
viol, tested = 0, 0
idv = 0.0
for d in range(-301, 302):
    if d % 2 == 0 or d % 3 == 0:
        continue
    for c in find_cycles(d, 4001):
        if len(c) < 3 or gcd(*c) != 1:
            continue
        o = analyse(c, d)
        if o["Y"] is None or o["K"] < 3:
            continue
        K, S = o["K"], o["S"]
        b = lambda r: (r + S) // K  # gap leaving rank r
        h_rank = [0] * K
        for i in range(K):
            h_rank[(i * S) % K] = o["h"][i]
        for n in range(1, min(K, 6)):
            key: dict = {}
            for j in range(K):
                back = [(j - t * S) % K for t in range(n, -1, -1)]  # ranks of the n+1 states ending at j
                gaps = tuple(b(r) for r in back[:-1])
                hs = tuple(h_rank[r] for r in back)
                cuts = sorted({(t * S) % K for t in range(n + 1)})
                arc = max(cc for cc in cuts if cc <= j)
                k = (arc, gaps, hs)
                res = o["Y"][j] % (2 * 3**n)
                tested += 1
                if k in key and key[k] != res:
                    viol += 1
                key.setdefault(k, res)
        # (iii) alpha identity
        q = pow(S, -1, K)
        z = [o["Y"][(i * S) % K] * 2 ** (-((i * S) % K) / K) / 4 for i in range(K)]
        zb = sum(z) / K
        al = 4 * (2 ** (1 / K) - 1) * zb / K
        for i in range(K):
            j = (i * S) % K
            if j == K - 1:
                continue
            lhs = o["D"][j] / (K * 2 ** (j / K)) - al
            rhs = 4 * 2 ** (1 / K) * (z[(i + q) % K] - z[i]) / K + 4 * (2 ** (1 / K) - 1) * (z[i] - zb) / K
            idv = max(idv, abs(lhs - rhs) / (1 + abs(lhs)))
print(f"(ii) residue determination: {tested} (cycle, n, rank) cases, {viol} violations")
print(f"(iii) alpha identity max relative deviation {idv:.2e}")
