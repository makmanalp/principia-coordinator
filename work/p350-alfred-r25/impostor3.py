"""Pandoro350: three-window test on Knight's evenly spaced word and the one-circuit word, as real cycles of 3x+Delta
(CONTROLS row 40 W+), and read with d=1."""
from __future__ import annotations

import random
import sys
from decimal import Decimal as D

sys.path.insert(0, "<repo>/work/p350-alfred-r25")
from tw import Lap

rng = random.Random(350)
for S, K in ((8, 5), (65, 41), (485, 306), (24727, 15601)):
    Delta = 2**S - 3**K
    words = {
        "evenly spaced": [((i + 1) * S) // K - (i * S) // K for i in range(K)],
        "one-circuit": [1] * (K - 1) + [S - K + 1],
    }
    for name, g in words.items():
        L = Lap(g, Delta)
        t = [0]
        for e in g[:-1]:
            t.append(t[-1] + e)
        x = sum(3 ** (K - 1 - k) * 2 ** t[k] for k in range(K))
        xs = [x]
        for e in g[:-1]:
            y = 3 * xs[-1] + Delta
            assert y % 2**e == 0 and (y >> e) % 2 == 1
            xs.append(y >> e)
        assert (3 * xs[-1] + Delta) == xs[0] << g[-1]
        # rank triples with common height
        if K <= 400:
            cand = [(r, a) for r in range(K) for a in range(1, (K - 1 - r) // 2 + 1)]
        else:
            cand = []
            while len(cand) < 4000:
                r = rng.randrange(K - 2)
                cand.append((r, rng.randrange(1, (K - 1 - r) // 2 + 1)))
        nt = npos = okd = fire1 = 0
        for r, a in cand:
            i0, i1, i2 = (L.pos_of_rank[r + m * a] for m in range(3))
            if not (L.h[i0] == L.h[i1] == L.h[i2]):
                continue
            nt += 1
            pos, Bd = L.bound(r, a, L.h[i0])
            if not pos:
                continue
            npos += 1
            E = xs[i0] - 2 * xs[i1] + xs[i2]
            okd += 0 < E < Bd
            _, B1 = L.bound(r, a, L.h[i0], dscale=1)
            n = 1
            while 2 * 3**n <= B1:
                n += 1
            Rs = E % (2 * 3**n)
            fire1 += not (0 < Rs < B1)
        print(f"({S},{K}) {name:13s} H={max(L.h)} Lam={float(L.lam):.3e}: common-height triples {nt}, with pos {npos}; "
              f"world d=Delta: 0<E<B_d on {okd}/{npos}; read with d=1: test fires on {fire1}/{npos}")
