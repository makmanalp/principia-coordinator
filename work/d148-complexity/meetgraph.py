"""Per-n meeting graph on the 2^k columns 2^k n + r (Dingus148, anton's priority experiment, first test).

An edge r ~ r' at n is certified by an actual orbit meeting T^i(2^k n + r) = T^j(2^k n + r').  Meetings are
transitive (orbits are forward-deterministic), so the classes of the graph at n are the classes of the
label 'cycle reached'.  This script measures, per world, how many classes the 2^k columns fall into and
how often a fixed pair is split, and checks tau(P,Q) <= tau(P,R) + tau(R,Q) for meeting times.
Run: python3 -I work/d148-complexity/meetgraph.py
"""
from __future__ import annotations

import random

K = 4
XMAX = 1 << 13


def step(n: int, d: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


def label(n: int, d: int, memo: dict[int, int]) -> int:
    path: list[int] = []
    x = n
    while x not in memo:
        if x in path:
            c = min(path[path.index(x):])
            for y in path:
                memo[y] = c
            return c
        path.append(x)
        x = step(x, d)
    for y in path:
        memo[y] = memo[x]
    return memo[x]


def tau(a: int, b: int, d: int, cap: int = 4000) -> int:
    """Least s such that the first s steps of both orbits contain a common point (cap if none)."""
    sa: dict[int, int] = {a: 0}
    sb: dict[int, int] = {b: 0}
    x, y = a, b
    for s in range(1, cap):
        if x in sb or y in sa or x == y:
            return s - 1
        x, y = step(x, d), step(y, d)
        sa.setdefault(x, s)
        sb.setdefault(y, s)
    return cap


def main() -> None:
    random.seed(148)
    print("world | mean #classes among the 16 columns (k=4) | share of n with 1 class | pair (r=1, r=3) split share | worst pair split share | best pair split share")
    for d in (1, 5, -1):
        memo: dict[int, int] = {}
        ncl = 0
        one = 0
        split = [[0] * 16 for _ in range(16)]
        for n in range(1, XMAX + 1):
            labs = [label((n << K) + r, d, memo) for r in range(16)]
            c = len(set(labs))
            ncl += c
            one += c == 1
            for r in range(16):
                for s in range(r + 1, 16):
                    split[r][s] += labs[r] != labs[s]
        pairs = [split[r][s] / XMAX for r in range(16) for s in range(r + 1, 16)]
        print(f"{d:+d} | {ncl / XMAX:.3f} | {one / XMAX:.4f} | {split[1][3] / XMAX:.4f} | {max(pairs):.4f} | {min(pairs):.4f}")
        viol = 0
        gain = 0
        trials = 0
        for _ in range(3000):
            n = random.randrange(1, XMAX)
            p, q, r = ((n << K) + random.randrange(16) for _ in range(3))
            if len({label(p, d, memo), label(q, d, memo), label(r, d, memo)}) > 1:
                continue
            trials += 1
            t_pq, t_pr, t_rq = tau(p, q, d), tau(p, r, d), tau(r, q, d)
            viol += t_pq > t_pr + t_rq
            gain += max(t_pr, t_rq) < t_pq
        print(f"   meeting times, {trials} same-class triples: tau(P,Q) > tau(P,R)+tau(R,Q) in {viol}; max(tau(P,R),tau(R,Q)) < tau(P,Q) in {gain}")


if __name__ == "__main__":
    main()
