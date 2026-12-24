"""Exact re-check and summary of the candidate lines printed by census.c.

usage: analyze.py OUT_A OUT_B ...   (files written by census.c)
For every 'M u t kind v qa qb' line: recompute the merge from scratch with Python integers,
decide affordability exactly (lower: 2^t <= 3^qa; swapped: 2^t <= 3^(qa-2)), and report.
Catalogue-free ternary depth of the cell: lower qa, swapped qb + 2 (v runs over a class mod 3^depth,
u over a class mod 2^t).  Stdlib only.
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction as F


def T(x: int) -> int:
    return (3 * x + 1) // 2 if x & 1 else x // 2


def recheck(u: int, t: int, kind: str, v: int, qa: int, qb: int) -> bool:
    a = 665 + 729 * u
    b = 9 * a - 10
    ca = cb = 0
    for _ in range(t):
        ca += a & 1
        cb += b & 1
        a, b = T(a), T(b)
    x, y = 665 + 729 * v, 9 * (665 + 729 * v) - 10
    ok = (a, b) == ((x, y) if kind == "lower" else (y, x))
    return ok and (ca, cb) == (qa, qb)


def main() -> None:
    rows = []
    stats = []
    for fn in sys.argv[1:]:
        for line in open(fn):
            p = line.split()
            if not p:
                continue
            if p[0] == "M":
                u, t, kind, v, qa, qb = int(p[1]), int(p[2]), p[3], int(p[4]), int(p[5]), int(p[6])
                assert recheck(u, t, kind, v, qa, qb), line
                aff = 2**t <= (3**qa if kind == "lower" else 3 ** (qa - 2))
                depth = qa if kind == "lower" else qb + 2
                rows.append((v, u, t, kind, qa, qb, aff, depth))
            elif p[0] == "N":
                print("NONUNIFORM", line.strip())
            elif p[0] == "#":
                stats.append(line.strip())
    for s in stats:
        print(s)
    rows.sort()
    aff = [r for r in rows if r[6]]
    print("candidates (uniform merges with v >= u):", len(rows), " affordable:", len(aff),
          " v>u but slope-unaffordable:", sum(1 for r in rows if not r[6] and r[0] > r[1]),
          " v == u:", sum(1 for r in rows if r[0] == r[1]))
    print("least bought v (catalogue-free):", aff[0] if aff else None)
    print("by kind:", Counter(r[3] for r in aff))
    print("by merge time t:", sorted(Counter(r[2] for r in aff).items()))
    words = {(r[2], r[1] % 2 ** r[2], r[3]) for r in aff}
    bt = Counter(w[0] for w in words)
    print("distinct affordable word classes (t, u mod 2^t) by t:", sorted(bt.items()))
    wd = {(r[2], r[1] % 2 ** r[2]): r[7] for r in aff}
    for tmax in (30, 31):
        mass3 = sum(F(1, 3**d) for (t, _), d in wd.items() if t <= tmax)
        mass2 = sum(F(1, 2**t) for (t, _) in wd if t <= tmax)
        print(f"merge time <= {tmax}: classes {sum(1 for (t, _) in wd if t <= tmax)}, "
              f"3-adic mass {float(mass3):.4e}, 2-adic donor mass {float(mass2):.4e}")
    print("min depth among affordable:", min(r[7] for r in aff), " min t:", min(r[2] for r in aff))
    print("first 15 bought v:  v u t kind qa qb depth D/O")
    for r in aff[:15]:
        v, u = r[0], r[1]
        print("  ", v, u, r[2], r[3], r[4], r[5], r[7], "%.4f" % ((2098 + 2304 * u) / (2098 + 2304 * v)))
    with open("merges_affordable.tsv", "w") as f:
        f.write("v\tu\tt\tkind\tqa\tqb\tdepth\n")
        for r in aff:
            f.write("\t".join(map(str, (r[0], r[1], r[2], r[3], r[4], r[5], r[7]))) + "\n")
    print("wrote merges_affordable.tsv:", len(aff), "rows; bought v below 4e9:", len({r[0] for r in aff if r[0] < 4 * 10**9}))


if __name__ == "__main__":
    main()
