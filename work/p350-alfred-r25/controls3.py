"""Pandoro350: 3x+d controls (CONTROLS rows 1, 3, 40) for the three-window test. Our cycle enumerator (p349)."""
from __future__ import annotations

import sys
from decimal import Decimal as D
from math import gcd

sys.path.insert(0, "<repo>/work/p349-alfred-r22-23")
sys.path.insert(0, "<repo>/work/p350-alfred-r25")
from controls import cycles  # ours (Pandoro349)
from tw import Lap, oddlift, triples

ncyc = ntrip = napplied = nfail_d = 0
fails1: list[tuple] = []
for d in range(5, 400, 2):
    if d % 3 == 0:
        continue
    for cyc in cycles(d, 60000, 30000):
        S = len(cyc)
        idx = [i for i, v in enumerate(cyc) if v % 2]
        K = len(idx)
        if K < 3 or gcd(S, K) != 1:
            continue
        xs = [cyc[i] for i in idx]
        gaps = [(idx[(j + 1) % K] - idx[j]) % S or S for j in range(K)]
        L = Lap(gaps, d)
        ncyc += 1
        # z-band check and Mbound
        z = [D(xs[i]) / D(2) ** (L.h[i] + D(i * S % K) / K) for i in range(K)]
        M = max(z)
        assert min(z) >= M * (-L.lam).exp() * (1 - D(10) ** -40) and M <= L.Mb
        N = 1
        while 2 * 3**N <= max(xs) * 4 + 10:
            N += 1
        N += 2
        R = L.residues(N)
        for i in range(K):
            assert R[i] == xs[i] % 3**N
        for r, a, (i0, i1, i2) in triples(L):
            ntrip += 1
            E = xs[i0] - 2 * xs[i1] + xs[i2]
            hc = L.h[i0]
            pos, Bd = L.bound(r, a, hc)
            _, B1 = L.bound(r, a, hc, dscale=1)
            # exact sandwich with actual M
            b = (D(a) / K * D(2).ln()).exp()
            c = D(2) ** (hc + D(r) / K) * M
            assert c * ((b - 1) ** 2 - (1 + b * b) * L.lq) - D(10) ** -30 <= E <= c * ((b - 1) ** 2 + 2 * b * L.lq) + D(10) ** -30
            for n in range(1, N + 1):
                Q = 2 * 3**n
                Rs = (oddlift(R[i0], n) - 2 * oddlift(R[i1], n) + oddlift(R[i2], n)) % Q
                assert (E - Rs) % Q == 0
                if pos and Bd < Q:
                    napplied += 1
                    if not (0 < Rs < Bd and Rs == E):
                        nfail_d += 1
                if pos and B1 < Q and not (0 < Rs < B1):
                    fails1.append((d, S, K, xs[0], r, a, n, Rs, float(B1), E))
print(f"coprime cycles K>=3, 5<=d<400: {ncyc}; equal-height rank triples: {ntrip}; (cycle,triple,n) where the d-test applies: {napplied}; false exclusions with d: {nfail_d}")
cyc1 = sorted({f[:4] for f in fails1})
print(f"read with d=1 the test excludes {len(cyc1)} real cycles ({len(fails1)} instances); first 8:")
seen = set()
for f in fails1:
    if f[:4] in seen:
        continue
    seen.add(f[:4])
    print(f"   d={f[0]} (S,K)=({f[1]},{f[2]}) x0={f[3]} ranks r={f[4]},a={f[5]} n={f[6]} R*={f[7]} B_1={f[8]:.2f} true E={f[9]}")
    if len(seen) >= 8:
        break
