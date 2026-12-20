"""Tie merge statistics: merge step j vs steps to the root / reference orbit (stdlib)."""
from __future__ import annotations
import json, sys


def T(q: int, x: int) -> int:
    return (q * x + 1) >> 1 if x & 1 else x >> 1


def merge(q: int, u: int, v: int, cap: int = 100000) -> tuple[int, int, int]:
    ou = ov = 0
    for j in range(cap):
        if u == v:
            return j, ou, ov
        ou += u & 1
        ov += v & 1
        u, v = T(q, u), T(q, v)
    raise ValueError("no merge")


def hit(q: int, n: int, orb: set[int], cap: int = 100000) -> int:
    for j in range(cap):
        if n in orb:
            return j
        n = T(q, n)
    return -1

for path in sys.argv[1:]:
    r = json.load(open(path)); q = r["q"]; edge = r["edge"]
    if r["root_only"]:
        orb = {r["ref"]}
    else:
        orb, x = set(), r["ref"]
        while x < 10**22:
            orb.add(x); x = T(q, x)
    rows = []
    for b, ms in r["mins"].items():
        b = int(b)
        ms = [m for m in ms if m & 1]
        if b > edge or len(ms) < 2:
            continue
        for k in range(1, len(ms)):
            j, ou, ov = merge(q, ms[0], ms[k])
            h = hit(q, ms[0], orb)
            rows.append((j, h, b, ms[0], ms[k]))
    before = [x for x in rows if x[0] < x[1]]
    at = [x for x in rows if x[0] >= x[1]]
    before.sort()
    late = sum(1 for x in before if x[1] - x[0] <= 6)
    early = sorted(x[0] for x in before if x[1] - x[0] > 6)
    print("  merges within 6 steps of root/orbit:", late, " earlier merges:", len(early), "their j min/med/max",
          (early[0], early[len(early) // 2], early[-1]) if early else None)
    print(path, "pairs", len(rows), "merge strictly before reaching root/orbit", len(before),
          "at/after", len(at), "earliest(j,hit,b,u,v)", before[:3], "latest-before", before[-2:] if before else None,
          "max j/hit before", max((x[0]/x[1] for x in before), default=None))
