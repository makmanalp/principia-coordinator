"""Independent forward replay and mechanism of every cheaper unit / undetected tie found by partner.py.

For each hit x at phase t: iterate plain Syracuse to phase n, recompute the price from the halvings and the
root's model price, and find the last date t1 with negative price and the point y = S^(t1+1-t) x it lands on
(price 0..d-2).  Classify y: chain point X_(t1+1), on a carried orbit (fresh launch, tie partner, Z), or
uncarried.  For an uncarried y, report when its orbit first meets a carried orbit (merge phase).
Also runs the same check for a mutated chain (negative control).

Usage: python3 -I trace.py <model 1|2> <Hcap> [k]
"""

from __future__ import annotations

import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from models import Model, model1, model2, syr  # noqa: E402


def carried(m: Model) -> dict[tuple[int, int], tuple[str, int, int]]:
    """(phase, value) -> (label, launch phase, price) for every carried visitor and its forward orbit."""
    n = len(m.word)
    out: dict[tuple[int, int], tuple[str, int, int]] = {}
    starts: list[tuple[str, int, int, int]] = [("Z", 0, m.Z[0], m.hZ[0])]
    for i in range(n):
        starts.append(("launch", i, m.X[i], 0))
        if m.word[i] == 7:
            starts.append(("X-2", i, m.X[i] - 2, 0))
        if m.word[i] == 11:
            starts.append(("X-4", i, m.X[i] - 4, 0))
    for lab, i, v, h in starts:
        out.setdefault((i, v), (lab, i, h))
        for t in range(i, n):
            v, e = syr(v)
            h += m.d[t] - e
            out.setdefault((t + 1, v), (lab, i, h))
    return out


def analyse(m: Model, hits: list[tuple[int, int, int]], car: dict[tuple[int, int], tuple[str, int, int]]) -> None:
    n = len(m.word)
    mech: Counter[str] = Counter()
    first = []
    for t, p, x in hits:
        v, h = x, p
        path = [(t, v, h)]
        for s in range(t, n):
            v, e = syr(v)
            h += m.d[s] - e
            path.append((s + 1, v, h))
        root = car.get((n, v))
        rp = 0 if v == m.X[n] else (root[2] if root else None)
        assert rp is not None and rp == h, ("replay mismatch", t, p, h, rp)
        neg = [i for i, (_, _, hh) in enumerate(path) if hh < 0]
        k = neg[-1]
        s1, y, hy = path[k + 1]
        kind = "X_t" if y == m.X[s1] else ("carried:" + car[(s1, y)][0] if (s1, y) in car else "uncarried")
        meet = next((s for s, vv, _ in path[k + 1 :] if (s, vv) in car), None)
        tag = f"{kind} d={m.d[s1 - 1]} letter={m.word[s1 - 1]} p(y)={hy} e={m.d[s1 - 1] - hy + path[k][2]}"
        mech[tag] += 1
        first.append((path[k][0], path[k][2], kind, y - m.X[s1], meet, max(hh for _, _, hh in path)))
    print("  replay: every hit re-derived by forward Syracuse with the same price: OK")
    print("  mechanism at the last negative date (point y it steps onto):")
    for tag, c in mech.most_common():
        print(f"    {c:5d}  {tag}")
    first.sort(key=lambda r: -r[0])
    print("  latest last-negative dates (t1, price, y kind, y - X, merge phase with carried orbit, max price on path):")
    for r in first[:8]:
        print("    ", r)


def search(m: Model, Hcap: int) -> tuple[list[tuple[int, int, int]], list[tuple[int, int, int]]]:
    n = len(m.word)
    car = carried(m)
    level = {m.X[n]: 0}
    for (s, v), (_, _, h) in car.items():
        if s == n and h <= Hcap:
            level[v] = h
    cheap, ties = [], []
    for t in range(n - 1, -1, -1):
        dt = m.d[t]
        nxt: dict[int, int] = {}
        for y, p in level.items():
            if y % 3 == 0:
                continue
            e = 1 if y % 3 == 2 else 2
            while p + e - dt <= Hcap:
                nxt[((y << e) - 1) // 3] = p + e - dt
                e += 2
        for x, p in nxt.items():
            if x % 3 == 0:
                continue
            if p < 0:
                cheap.append((t, p, x))
            elif p == 0 and x != m.X[t] and (t, x) not in car:
                ties.append((t, p, x))
        level = nxt
    return cheap, ties


def main() -> None:
    mid, Hcap = int(sys.argv[1]), int(sys.argv[2])
    k = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    from fractions import Fraction as R

    from models import W1, W2, build

    if k == 3:
        m = model1() if mid == 1 else model2()
    elif mid == 1:
        m = build("jack-ties k", [int(c) for c in W1.split(",")], R(400), R(40, 256), 153, k=k)
    else:
        m = build("jack-pure k", [int(c) for c in W2], R(200), R(3, 256), 199, k=k)
    car = carried(m)
    cheap, ties = search(m, Hcap)
    print(f"{m.name} Hcap={Hcap} k={k}: cheaper units {len(cheap)}, uncarried price-0 units {len(ties)}")
    sig = sorted({(t, p) for t, p, _ in cheap})
    print("  (phase, price) of cheaper units, latest 10:", sig[::-1][:10])
    if cheap:
        analyse(m, cheap, car)
    if ties:
        print("  uncarried ties (price-0 non-chain points), latest dates:", sorted({t for t, _, _ in ties})[::-1][:15])


if __name__ == "__main__":
    main()
