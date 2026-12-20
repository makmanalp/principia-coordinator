"""List reducible words at the critical K with all parameter sets and images."""
from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from descent import candidates, canon, gaps_of, kcrit, lyndon, values, word_from_gaps

for P in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    K = kcrit(P)
    ws = [w for w in lyndon(P) if w.count("1") == K]
    rank = {w: i for i, (m, w) in enumerate(sorted((min(values(w)), w) for w in ws))}
    print(f"== P={P} K={K} words={len(ws)} (rank 0 = least minimum)")
    for w in ws:
        for row in ("odd", "even"):
            g, _ = gaps_of(w, row)
            cs = list(candidates(g, row))
            if cs:
                imgs = sorted({(rank[canon(word_from_gaps(gn, row))]) for *_, gn in cs})
                ps = sorted({(h, a, r, b) for h, a, r, b, _ in cs})
                print(f"  {w} rank {rank[w]} {row} gaps {''.join(map(str, g))} params {ps} -> ranks {imgs}")
