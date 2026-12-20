"""Extra probes: deeper item 2, M mod 8^r for lam=1, first-loss depths for item 3."""

from __future__ import annotations
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from maps1221 import T3_table, item2

tab = T3_table()
R = int(sys.argv[1])
for lr in (3, 1):
    res = item2(tab, lr, R)
    for r, s in res.items():
        p = 8 ** (r - 1)
        cls = sorted({(la % p, m % p) for la, m in s})
        mr = sorted({m for _, m in s})
        print(
            f"lam={lr} r={r} pairs={len(s)} classes mod 8^(r-1)={cls if len(cls) <= 6 else len(cls)} "
            f"distinct M mod 8^r={mr if len(mr) <= 6 else len(mr)}"
        )
