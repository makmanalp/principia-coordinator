"""Two-world control for first-cut comparison recursions on the pair (8n+5, 8n+6). Dingus153, 20 Dec 2026.

Written from anton's description (msg ab5b06d4): freeze both endpoints at their first downward cut,
compare through the landing points, count congestion. This script only measures the sign-blind
quantities such a recursion can use, side by side in 3x+1 and 3x-1, plus the label disagreement.
Stdlib only. Usage: python3 -I cut_control.py JMAX
"""
import sys
from collections import Counter

JMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 16
V = 1 << 10


def run(d: int) -> None:
    def T(x: int) -> int:
        return x >> 1 if not x & 1 else (3 * x + d) >> 1

    term: dict[int, int] = {}

    def small(x0: int) -> int:
        seen = []
        s = set()
        x = x0
        while x not in s:
            s.add(x)
            seen.append(x)
            x = T(x)
        return min(seen[seen.index(x):])

    for x in range(1, V):
        term[x] = small(x)

    def cut(x: int):
        """orbit segment from x to its first point below x (inclusive)"""
        seg = [x]
        y = x
        while True:
            y = T(y)
            seg.append(y)
            if y < x:
                return seg

    def terminal(x: int) -> int:
        stack = []
        while x not in term:
            stack.append(x)
            x = cut(x)[-1]
        t = term[x]
        for y in stack:
            term[y] = t
        return t

    def enter(x: int, H: int) -> int:
        while x >= H:
            x = T(x)
        return x

    print(f"== world 3x{d:+d}  pair (8n+5, 8n+6)")
    print(" j | rows | merged@cut | unmerged | distinct landing pairs | max pair cong | max point cong |"
          " dis/unmerged | f(1,0)/rows | f(0,1)/rows | a_H=b_H (H=2^8) | cross/unmerged@H")
    for j in range(8, JMAX + 1):
        rows = merged = dis = v10 = v01 = eqH = crossH = 0
        pairs: Counter = Counter()
        pts: Counter = Counter()
        for n in range(1 << j, 1 << (j + 1)):
            rows += 1
            sp, sq = cut(8 * n + 5), cut(8 * n + 6)
            a, b = sp[-1], sq[-1]
            if a == b or set(sp) & set(sq):
                merged += 1
                continue
            pairs[(a, b)] += 1
            pts[a] += 1
            pts[b] += 1
            ta, tb = terminal(a), terminal(b)
            if ta != tb:
                dis += 1
                if ta == 1:
                    v10 += 1
                if tb == 1:
                    v01 += 1
            ah, bh = enter(a, 256), enter(b, 256)
            if ah == bh:
                eqH += 1
            elif terminal(ah) != terminal(bh):
                crossH += 1
        un = rows - merged
        print(f"{j:2d} | {rows} | {merged/rows:.4f} | {un} | {len(pairs)} | {max(pairs.values())} |"
              f" {max(pts.values())} | {dis/un:.4f} | {v10/rows:.4f} | {v01/rows:.4f} | {eqH/un:.4f} | {crossH/un:.4f}")
    ts = Counter(terminal(x) for x in range(1, 1 << 16))
    print("   terminals (orbit minima) and fibre shares below 2^16:",
          {t: round(c / (1 << 16), 4) for t, c in sorted(ts.items())})


for d in (1, -1):
    run(d)
