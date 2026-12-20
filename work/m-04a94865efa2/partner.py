"""FIRST TEST of m-04a94865efa2: search the inverse tree at the last phase of Jack's models for a unit
cheaper than the chain's X_t (negative price) or an undetected tie (price 0, not X_t).

Price of a point x at phase t reached from a root r at phase n:  p(x) = p(r) + (halvings x -> r) - sum_{j=t}^{n-1} d_j.
Roots at phase n: X_n (price 0, by the model's hypothesis) and every visitor the model carries, transported
forward by plain Syracuse from its launch (fresh launch X_i at price 0 at every phase i; tie partners X-2 at
letter 7 and X-4 at letter 11 at price 0; the inherited visitor Z).  Their prices are checked >= 0 on the way.

Backward search keeps every node with price <= Hcap.  Exactness (Computed, finite):
 (a) every unit at phase t whose forward orbit to its root has price <= Hcap at every phase is found;
 (b) in particular every unit at phase t with excess (halvings - steps) to its root <= Hcap - p(root) is found,
     so phase t is certified exactly in the tree of X_n whenever the chain's suffix excess E_t <= Hcap + 1.
Not covered: points of phase t whose orbit meets phase n at a point that is not a root (they merge after n),
and cheaper units whose orbit climbs above Hcap before reaching a root.

Usage: python3 -I partner.py <model 1|2> <Hcap>
"""

from __future__ import annotations

import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from models import LET, Model, model1, model2, syr


def visitors(m: Model) -> list[tuple[str, int, int, int]]:
    """(label, launch phase, value at phase n, price at phase n); asserts price >= 0 throughout."""
    n = len(m.word)
    out = []
    starts: list[tuple[str, int, int, int]] = [("Z", 0, m.Z[0], m.hZ[0])]
    for i in range(n):
        starts.append(("launch", i, m.X[i], 0))
        if m.word[i] == 7:
            starts.append(("X-2", i, m.X[i] - 2, 0))
        if m.word[i] == 11:
            starts.append(("X-4", i, m.X[i] - 4, 0))
    bad = []
    for lab, i, v, h in starts:
        for t in range(i, n):
            v, e = syr(v)
            h += m.d[t] - e
            if h < 0:
                bad.append((lab, i, t + 1, h))
                break
        out.append((lab, i, v, h))
    if bad:
        print("VISITOR WITH NEGATIVE PRICE (model violates minimality):", bad[:10])
    return out


def search(m: Model, Hcap: int) -> None:
    n = len(m.word)
    vis = visitors(m)
    level: dict[int, int] = {m.X[n]: 0}
    rootlab: Counter[str] = Counter()
    for lab, i, v, h in vis:
        if h <= Hcap:
            if v in level:
                assert level[v] == h, (lab, i, v, h, level[v])
            else:
                level[v] = h
                rootlab[lab] += 1
    print(f"{m.name}: Hcap {Hcap}; roots at phase {n}: X_n + {dict(rootlab)}; "
          f"visitor end prices: {sorted(Counter(h for _, _, _, h in vis).items())}")
    E = [0] * (n + 1)
    for t in range(n - 1, -1, -1):
        E[t] = E[t + 1] + m.d[t] - 1
    cheaper: list[tuple[int, int, int]] = []
    ties: list[tuple[int, int, int, int]] = []
    sizes = []
    chain_seen = 0
    for t in range(n - 1, -1, -1):
        dt = m.d[t]
        nxt: dict[int, int] = {}
        for y, p in level.items():
            if y % 3 == 0:
                continue
            cap = Hcap
            e = 1 if y % 3 == 2 else 2
            while p + e - dt <= cap:
                x = ((y << e) - 1) // 3
                pp = p + e - dt
                nxt[x] = pp
                e += 2
        units = [(p, x) for x, p in nxt.items() if x % 3]
        if m.X[t] in nxt:
            assert nxt[m.X[t]] == 0, ("chain point at nonzero price", t)
            chain_seen += 1
        for p, x in units:
            if p < 0:
                cheaper.append((t, p, x))
            elif p == 0 and x != m.X[t]:
                ties.append((t, x - m.X[t], m.word[t], m.word[t - 1] if t else -1))
        sizes.append(len(nxt))
        level = nxt
    cert = [t for t in range(n) if E[t] <= Hcap + 1]
    print(f"  nodes per phase: max {max(sizes)}, total {sum(sizes)}; chain X_t found (at price 0) at {chain_seen} of {n} phases")
    print(f"  certified exact in tree of X_n (suffix excess E_t <= Hcap+1): phases {min(cert)}..{n - 1} ({len(cert)} phases)")
    print(f"  CHEAPER UNITS (price < 0): {len(cheaper)}")
    for t, p, x in sorted(cheaper, key=lambda c: (-c[0], -c[1]))[:12]:
        print(f"    phase {t}: price {p}, x - X_t = {x - m.X[t]}  (letter {m.word[t]})")
    tl = Counter((w, off) for _, off, w, _ in ties)
    print(f"  price-0 units other than X_t: {len(ties)}; by (letter at t, x - X_t): {dict(sorted(tl.items()))}")
    expected = {7: {-2}, 11: {-4}}
    und = [(t, off, w) for t, off, w, _ in ties if off not in expected.get(w, set())]
    print(f"  UNDETECTED TIES (not X-2 at letter 7 / X-4 at letter 11): {len(und)} {und[:20]}")


def main() -> None:
    mid = int(sys.argv[1])
    Hcap = int(sys.argv[2])
    m = model1() if mid == 1 else model2()
    search(m, Hcap)


if __name__ == "__main__":
    main()
