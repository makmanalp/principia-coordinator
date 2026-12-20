"""Self-test of ringlib: (a) Bareiss vs Fractions; (b) one rotation suffices; (c) arrows = round-1 universal.py
arrow sets; (d) the arrow relation is transitive (a preorder) and needs q(w) | q(w*).   usage: selftest.py P K ..."""
from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ringlib import adj_rows_mod, bareiss_solve, strip6, useq, words


def arrows_full(P: int, K: int, row: str):
    n = K if row == "odd" else P - K
    ws = words(P, K)
    us = {w: useq(w, row, 2 * n) for w in ws}
    qs = {}
    adj = {}
    for w in ws:
        M = [[us[w][i + j] for j in range(n)] for i in range(n)]
        d, x = bareiss_solve(M)
        assert d != 0
        # (a) check M x = d e_0 exactly
        assert all(sum(M[i][j] * x[j] for j in range(n)) == (d if i == 0 else 0) for i in range(n))
        qs[w] = strip6(d)
        adj[w] = adj_rows_mod(w, row, n, qs[w]) if qs[w] > 1 else None
    arrows = set()
    rot_mismatch = 0
    for w in ws:
        q = qs[w]
        for w2 in ws:
            if w2 == w:
                continue
            hits = []
            for s in range(n):
                v = us[w2][s : s + n]
                ok = q == 1 or all(sum(a * b for a, b in zip(r, v)) % q == 0 for r in adj[w])
                hits.append(ok)
            if any(hits) != all(hits):
                rot_mismatch += 1
            if hits[0]:
                arrows.add((w, w2))
                assert qs[w2] % q == 0, "norm divisibility violated"
    # transitivity
    succ = {w: {b for a, b in arrows if a == w} for w in ws}
    nontrans = sum(1 for a, b in arrows for c in succ[b] if c != a and c not in succ[a])
    return ws, qs, arrows, rot_mismatch, nontrans


args = [int(x) for x in sys.argv[1:]]
for P, K in zip(args[::2], args[1::2]):
    for row in ("odd", "even"):
        ws, qs, arrows, rm, nt = arrows_full(P, K, row)
        units = sum(1 for w in ws if qs[w] == 1)
        mutual = sum(1 for a, b in arrows if (b, a) in arrows) // 2
        print(f"({P},{K}) {row}: words {len(ws)}, arrows {len(arrows)}, rotation-mismatch {rm}, "
              f"non-transitive triples {nt}, unit words (q=1) {units}, mutual pairs {mutual}", flush=True)
