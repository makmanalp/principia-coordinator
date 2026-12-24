"""Least donor u (any price) of each small v, with FULL orbits (no dip rule).  Stdlib only.
usage: least_donor.py U VMAX  -> for each v <= VMAX the least u < U with a pair merge u -> v."""
from __future__ import annotations

import sys

U, VMAX = int(sys.argv[1]), int(sys.argv[2])
best: dict[int, tuple[int, int, str]] = {}
for u in range(U):
    a = 665 + 729 * u
    b = 9 * a - 10
    t = 0
    while a > 2:
        a = (3 * a + 1) >> 1 if a & 1 else a >> 1
        b = (3 * b + 1) >> 1 if b & 1 else b >> 1
        t += 1
        if b == 9 * a - 10 and a % 729 == 665:
            v, kind = (a - 665) // 729, "lower"
        elif a == 9 * b - 10 and b % 729 == 665:
            v, kind = (b - 665) // 729, "swapped"
        else:
            continue
        if v <= VMAX and v not in best:
            best[v] = (u, t, kind)
for v in range(VMAX + 1):
    if v in best:
        u, t, kind = best[v]
        print(f"| {v} | {u} | {t} | {kind} | {(2098 + 2304 * u) / (2098 + 2304 * v):.1f} |")
    else:
        print(f"| {v} | none below {U} | | | |")
