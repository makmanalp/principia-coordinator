"""Pandoro202: stdlib reference for column pattern counts (exact integers).

World d: T(m) = m/2 (m even), (3m+d)/2 (m odd) on positive integers.
Column r at depth k: x_r(n) = f(2^k n + r), n = 1..X.  Counts: singles #{x_r = 1},
pairs #{x_i = x_j = 1}, triples #{x_i = x_j = x_l = 1} (all triples; the 8 patterns of a
triple follow by inclusion-exclusion).  Labels: basin indicators B<c> (c = cycle minimum),
div5 = [5 | m], avoid5 = [orbit never visits 5] (d = 1), reach1 = B1.
Usage: python3 -I triples_ref.py d logX k X1 [X2 ...] < c_output  -> compares with counts.c output.
"""
from __future__ import annotations

import sys
from itertools import combinations


def step(m: int, d: int) -> int:
    return m // 2 if m % 2 == 0 else (3 * m + d) // 2


def labels(M: int, d: int) -> tuple[list[int], list[bool]]:
    """Cycle minimum and visits-5 flag for 1 <= m < M (brute force with memo by path)."""
    cmin = [0] * M
    v5 = [False] * M
    for m in range(1, M):
        path: list[int] = []
        seen: set[int] = set()
        x = m
        while not (x < m and x >= 1) and x not in seen:
            seen.add(x)
            path.append(x)
            x = step(x, d)
        if x in seen:  # m lies on or leads to a new cycle with all elements >= m
            i = path.index(x)
            cmin[m] = min(path[i:])
            v5[m] = 5 in path
        else:
            cmin[m] = cmin[x]
            v5[m] = v5[x] or (5 in path)
    return cmin, v5


def main() -> None:
    d, logX, k = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    cps = [int(a) for a in sys.argv[4:]]
    X = 1 << logX
    C = 1 << k
    cmin, v5 = labels((X + 1) << k, d)
    names: dict[str, list[int]] = {}
    basins = sorted(set(cmin[1:]))
    if d != 1:
        for c in basins:
            names[f"B{c}"] = [1 if cmin[m] == c else 0 for m in range(len(cmin))]
    if d == 5:
        names["div5"] = [1 if m % 5 == 0 else 0 for m in range(len(cmin))]
    if d == 1:
        names["avoid5"] = [0 if v5[m] else 1 for m in range(len(cmin))]
        names["reach1"] = [1 if cmin[m] == 1 else 0 for m in range(len(cmin))]
    ref: dict[tuple[str, int, str], list[int]] = {}
    for name, f in names.items():
        cols = [[f[(n << k) + r] for n in range(1, X + 1)] for r in range(C)]

        def cum(v: list[int]) -> list[int]:
            return [sum(v[:x]) for x in cps]

        for r in range(C):
            ref[(name, k, f"S {r}")] = cum(cols[r])
        for i, j in combinations(range(C), 2):
            ref[(name, k, f"P {i} {j}")] = cum([a & b for a, b in zip(cols[i], cols[j])])
        for i, j, l in combinations(range(C), 3):
            ref[(name, k, f"T {i} {j} {l}")] = cum(
                [a & b & c for a, b, c in zip(cols[i], cols[j], cols[l])]
            )
    checked = bad = 0
    cur: tuple[str, int] | None = None
    for line in sys.stdin:
        parts = line.split()
        if parts[0] == "L":
            cur = (parts[1], int(parts[2]))
            continue
        if cur is None or cur[1] != k:
            continue
        nkey = {"S": 2, "P": 3, "T": 4}[parts[0]]
        key = (cur[0], cur[1], " ".join(parts[:nkey]))
        got = [int(a) for a in parts[nkey:]]
        checked += 1
        if ref.get(key) != got:
            bad += 1
            if bad < 5:
                print("MISMATCH", key, got, ref.get(key))
    print(f"world {d} k={k} X={cps}: basins {basins}; checked {checked} lines, mismatches {bad}")


if __name__ == "__main__":
    main()
