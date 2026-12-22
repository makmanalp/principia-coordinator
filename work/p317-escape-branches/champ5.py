"""5x+1: first contacts of all y <= Y with the (apparently divergent) orbit of 7, stdlib only.

Labels: hit (d, i) with i <= n (the first n orbit indices); 'cycle' (enters 1, 13 or 17 cycle);
'lost' (exceeds 2^cap bits without either) -- 'lost' is apparently-divergent, not proved.
Run: python3 -I champ5.py <log2 Y> <n> <cap_bits> <B>
"""

from __future__ import annotations

import math
import sys


def T(x: int) -> int:
    return x // 2 if x % 2 == 0 else (5 * x + 1) // 2


def main() -> None:
    ly, n, cap, B = (int(s) for s in sys.argv[1:5])
    xs = [7]
    for _ in range(n):
        xs.append(T(xs[-1]))
    pos = {x: i for i, x in enumerate(xs)}
    assert len(pos) == len(xs)
    cyc = {1, 3, 8, 4, 2, 13, 33, 83, 208, 104, 52, 26, 17, 43, 108, 54, 27, 68, 34}
    J = [0]
    for x in xs[:-1]:
        J.append(J[-1] + x % 2)
    memo: dict[int, tuple[int, int, int]] = {}  # i=-1 cycle, -2 lost
    lim = 2**cap
    best: dict[tuple[int, int], tuple[float, int]] = {}
    stats = {"hit": 0, "cycle": 0, "lost": 0, "pre": 0}
    for y in range(1, 2**ly + 1):
        if y in pos:
            continue
        if y in cyc:
            stats["cycle"] += 1
            continue
        path, x = [], y
        while x not in pos and x not in memo and x not in cyc and x < lim:
            path.append(x)
            x = T(x)
        if x in pos:
            i, d, j = pos[x], 0, 0
        elif x in memo:
            i, d, j = memo[x]
        else:
            i, d, j = (-1 if x in cyc else -2), 0, 0
        for z in reversed(path):
            d += 1
            j += z % 2
            if z < 2**40:
                memo[z] = (i, d, j)
        i, d, j = memo[y]
        if i == -1:
            stats["cycle"] += 1
        elif i == -2:
            stats["lost"] += 1
        elif i == 0:
            stats["pre"] += 1
        else:
            stats["hit"] += 1
            lg = j * math.log(5) - d * math.log(2)
            k = (d, i)
            if k not in best or lg > best[k][0]:
                best[k] = (lg, y)
    lgM = [J[i] * math.log(5) - i * math.log(2) for i in range(n + 1)]
    print(f"5x+1 orbit of 7, n={n}, Y=2^{ly}, cap 2^{cap}: {stats}, pairs hit {len(best)}")
    print("stretch   log2X range    pairs  N(1e-1) N(1e-2) N(1e-3)  max log10 g  max index-depth gap")
    for s in range(1, n + 1, B):
        idx = range(s, min(s + B, n + 1))
        ps = [(k, v) for k, v in best.items() if s <= k[1] < s + B]
        gs = [(v[0] - lgM[k[1]]) / math.log(10) for k, v in ps]
        lx = [math.log2(xs[i]) for i in idx]
        print(
            f"{s:4d}-{idx[-1]:<4d} {min(lx):6.1f}-{max(lx):6.1f}  {len(ps):6d}  "
            f"{sum(g >= -1 for g in gs):6d}  {sum(g >= -2 for g in gs):6d}  {sum(g >= -3 for g in gs):6d}   "
            f"{max(gs) if gs else float('nan'):8.2f}"
        )


if __name__ == "__main__":
    main()
