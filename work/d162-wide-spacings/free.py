"""Root-free search: all signed schedules (any P(2)) on the full two-distance language; list non-monomials."""
from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import search as S  # noqa: E402

s, r, d = map(int, sys.argv[1:4])
verts, edges, sols, nodes = S.search(s, r, d, free=True, maxsol=10000)
non = []
for g, _k in sols:
    ci, odd = S.poly(g, d)
    if sum(1 for c in ci if c) > 1:
        non.append((ci, odd))
print(f"(s,r)=({s},{r}) d={d}: windows={len(verts)} nodes={nodes} solutions={len(sols)} non-monomial={len(non)}")
for ci, odd in non[:12]:
    print("   c_0..c_d =", ci, "D =", odd, "P(2) =", sum(c * 2 ** j for j, c in enumerate(ci)),
          "P(3) =", sum(c * 3 ** j for j, c in enumerate(ci)))
