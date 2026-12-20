"""Negative controls for q1prime.py: a non-commuting map and a mutated T^3 table."""

from __future__ import annotations

import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import q1prime as q  # noqa: E402
from maps1221 import T3_table, safe_depth  # noqa: E402

for G in [(Fr(2), Fr(9)), (Fr(5, 3), Fr(14, 3) + 2**10)]:
    ns = q.node_states(G, 5)
    on = {(a, b) for a, b, _ in ns} <= set(q.LIST5)
    print(G, "nodes (lam,E,d) to depth 5:", len(ns), "all on 5-list:", on)
tab = T3_table({1: 15})
safe = [(la, e) for la in range(3, 64, 8) for e in range(64) if safe_depth(Fr(la), Fr(e), 2, tab)]
print("mutated h1=15: depth-2 safe pairs", len(safe), sorted({(la % 8, (la + e) % 8) for la, e in safe}))
for mut in ({1: 15}, {6: 18}):
    tab = T3_table(mut)
    safe = [(la, e) for la in range(3, 512, 8) for e in range(512) if safe_depth(Fr(la), Fr(e), 3, tab)]
    print(f"mutated {mut}: depth-3 safe pairs {len(safe)}; (lam,M) classes mod 64:",
          sorted({(la % 64, (la + e) % 64) for la, e in safe}))
