"""Coda: exact small-n search for hits of Alfred's Z_n test (b678478a), for 3x+d (d = 1, and the 3x+5 control).
Inverse words from Y: z_{j} = (2^{e_j} z_{j-1} - d)/3 (odd positive integers), P_j = 3^j 2^{-s_j} <= 1,
B_j = (d/3) sum_{i<=j} P_i, so z_j = (Y - B_j)/P_j. Hit at depth n: s_n <= 13n, Y > 1 odd, ceil(B_n) = Y,
1/4 <= Y - B_n <= 1/2.  Z_n = 3^n * sum over hits of 2^{-s_n}.  Pruning: B is increasing; future P_i <= min(1, P (3/2)^k)."""
import sys
from fractions import Fraction as F
def search(d, n):
    hits = {}
    Zsum = F(0)
    ymax = (d * n) // 3 + 2
    for Y in range(3, ymax + 1, 2):
        lo, hi = F(Y) - F(1, 2), F(Y) - F(1, 4)
        stack = [(Y, 0, F(1), F(0), 0)]          # z, j, P_j, B_j, s_j
        while stack:
            z, j, P, B, s = stack.pop()
            if j == n:
                if lo <= B <= hi and s <= 13 * n:
                    hits.setdefault(Y, 0); hits[Y] += 1
                    Zsum += F(3 ** n, 2 ** s)
                continue
            e = 1
            while True:
                if s + e > 13 * n:
                    break
                P2 = P * 3 / 2 ** e
                if P2 <= 1 and (2 ** e * z - d) % 3 == 0:
                    B2 = B + F(d, 3) * P2
                    if B2 <= hi:
                        # optimistic future gain
                        fut, p = F(0), P2
                        for _ in range(n - j - 1):
                            p = min(F(1), p * F(3, 2)); fut += p
                        if B2 + F(d, 3) * fut >= lo:
                            stack.append(((2 ** e * z - d) // 3, j + 1, P2, B2, s + e))
                        else:
                            if P2 < 1:            # larger e only lowers the future
                                break
                e += 1
                if P * 3 / 2 ** e < F(1, 10 ** 6) and e > 60:
                    break
    return hits, Zsum
for d in (1, 5):
    for n in range(4, int(sys.argv[1]) + 1):
        h, Z = search(d, n)
        print(f"3x+{d}  n={n:2d}: hits by Y {dict(sorted(h.items()))}  Z_n = {float(Z):.6g}", flush=True)
