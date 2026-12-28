"""Replay of Anton 998a114e: min shortcut cost of a 14-odd-step backward path to a 3-coprime odd predecessor,
over all residues mod 3^15 (own code, numpy DP)."""
import numpy as np
INF = 10**6
AMAX = 40
cost = {1: np.array([INF, 0, 0], dtype=np.int64)}   # level 1: x mod 3, must be coprime
for e in range(2, 16):
    M, Mp = 3**e, 3**(e-1)
    y = np.arange(M, dtype=np.int64)
    best = np.full(M, INF, dtype=np.int64)
    prev = cost[e-1]
    for a in range(0, AMAX):
        p2 = pow(2, a+1, 3*M)
        num = (p2 * y - 1) % (3*M)          # need divisible by 3 (as integer, mod 3M suffices)
        ok = (num % 3 == 0) & (y % 3 != 0)
        x = (num // 3) % Mp
        cand = np.where(ok, a + 1 + prev[x], INF)
        best = np.minimum(best, cand)
    cost[e] = best
c15 = cost[15]
units = (np.arange(3**15) % 3 != 0)
mx = int(c15[units].max())
print('max over 3-coprime residues mod 3^15 of min cost (14 odd steps back):', mx)
print('histogram tail:', {int(v): int((c15[units] == v).sum()) for v in range(mx-3, mx+1)})
