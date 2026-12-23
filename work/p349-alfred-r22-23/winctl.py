"""Pandoro349: window-distinctness control on 3x+d cycles. Lemma (d-form): the n gaps before an odd site fix
x mod 2*3^n; with x < 2^(H+1) d Z, windows of length n_d (2*3^n_d >= 2^(H+1) d Z) are pairwise distinct.
Read with d = 1 (n_1 from 2^(H+1) Z), it must fail on some controls."""
from __future__ import annotations

import sys
from decimal import Decimal

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from controls import LN2, LN3, cycles  # noqa: E402


def nmin(bound: Decimal) -> int:
    n = 0
    while 2 * Decimal(3) ** n < bound:
        n += 1
    return n


tested = fail_d = fail_1 = 0
ex = []
for d in range(1, 400, 2):
    if d % 3:
        for cyc in cycles(d, 60000, 30000):
            S = len(cyc)
            idx = [i for i, v in enumerate(cyc) if v % 2]
            K = len(idx)
            if K < 2:
                continue
            gaps = [(idx[(j + 1) % K] - idx[j]) % S or S for j in range(K)]
            lam = S * LN2 - K * LN3
            Z = Decimal(K) / (3 * lam)
            t = [0]
            for e in gaps[:-1]:
                t.append(t[-1] + e)
            H = max((i * S) // K - t[i] for i in range(K)) - min((i * S) // K - t[i] for i in range(K))
            tested += 1
            for bound, tag in ((2 ** (H + 1) * d * Z, "d"), (2 ** (H + 1) * Z, "1")):
                n = nmin(bound)
                if n >= K:
                    continue
                ws = {tuple(gaps[(j - n + k) % K] for k in range(n)) for j in range(K)}
                if len(ws) < K:
                    if tag == "d":
                        fail_d += 1
                    else:
                        fail_1 += 1
                        if len(ex) < 4:
                            ex.append((d, S, K, H, n, K - len(ws)))
print(f"cycles tested {tested}; duplicate windows at n_d: {fail_d} (must be 0); at the d=1 reading n_1: {fail_1}")
for e in ex:
    print(f"   d={e[0]} (S,K)=({e[1]},{e[2]}) H={e[3]} n_1={e[4]} duplicates={e[5]}")
