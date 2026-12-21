"""Stdlib reference for rm.py, written from the definitions of n-0003eeabed.

Components by union-find over [1, L] (one undirected edge y -- T(y) for each y <= L
with T(y) <= L, none out of the plant), least member = minimum of the component, labels
by a direct walk, and one loop over every Hankel cell (n, j) and depth t as in
work/d168-label-disagreement/ld_ref.py. Prints, for each bit, the full disagreement
count and the counts split by the pair of least members (both <= k^3), in the same
JSON layout as rm.py (fields world, k, cap, bit, D_all, pairs).
Cost about 2^(2k-5) (d+1) cell visits: use k <= 14.

Run: python3 rm_ref.py 13 3x+1p5 3X
"""

from __future__ import annotations

import json
import sys

WORLDS: dict[str, tuple[int, int, int]] = {
    "3x+1": (3, 1, 0),
    "3x-1": (3, -1, 0),
    "3x+5": (3, 5, 0),
    "3x+1p5": (3, 1, 5),
    "5x+1": (5, 1, 0),
}


def main() -> None:
    k, world, cap_name = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    q, add, plant = WORLDS[world]
    big, n = 1 << k, 1 << (k - 5)
    cap = {"3X": 3 * big, "kX": k * big, "64X": 64 * big}[cap_name]
    bmax = k**3

    def step(x: int) -> int:
        return (q * x + add) // 2 if x & 1 else x // 2

    parent = list(range(cap + 1))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for y in range(1, cap + 1):
        z = step(y)
        if y != plant and 1 <= z <= cap:
            ry, rz = find(y), find(z)
            if ry != rz:
                parent[max(ry, rz)] = min(ry, rz)  # root = least member

    def least(y: int) -> int:
        return find(y) if y <= cap else y

    one_root = find(1)

    def labels(y: int) -> tuple[int, int, int]:
        """(stay, cyc, not1) bits of the walk from y."""
        seen: set[int] = set()
        while y <= cap and y not in seen and y != plant:
            seen.add(y)
            y = step(y)
        if y > cap:
            return 1, 0, 1
        if y == plant:
            return 0, 1, 1
        live = int(find(y) != one_root)  # a cycle other than the one through 1
        return 0, live, live

    ws = [32] + [
        min(64 << (t * (t + 1) - 1).bit_length(), 256 << ((k - t - 13) // 2))
        for t in range(1, k - 12)
    ]
    end: list[int] = []
    first: list[int] = []
    for x in range(big, 2 * big + n - 1):
        y, ph = x, 0
        for i in range(1, k + 1):
            y = step(y)
            if not ph and y > cap:
                ph = i
        end.append(y)
        first.append(ph)
    lab = [labels(y) for y in end]
    mem = [least(y) for y in end]
    names = ("stay", "cyc", "not1")
    full = [0, 0, 0]
    split: list[dict[tuple[int, int], int]] = [{}, {}, {}]
    for row in range(big, 2 * big):
        for j in range(n):
            i1 = row + j - big
            for t, w in enumerate(ws):
                if t and first[i1] != t:
                    continue
                i2 = row + (j - ((j >> t) % w << t)) - big
                a1, a2 = mem[i1], mem[i2]
                for b in range(3):
                    if lab[i1][b] != lab[i2][b]:
                        full[b] += 1
                        if a1 <= bmax and a2 <= bmax:
                            key = (min(a1, a2), max(a1, a2))
                            split[b][key] = split[b].get(key, 0) + 1
    for b in range(3):
        print(
            json.dumps(
                {
                    "world": world,
                    "k": k,
                    "cap": cap_name,
                    "bit": names[b],
                    "D_all": full[b],
                    "pairs": sorted(
                        ([p[0], p[1], v] for p, v in split[b].items()),
                        key=lambda r: (-r[2], r[0], r[1]),
                    ),
                }
            )
        )


if __name__ == "__main__":
    main()
