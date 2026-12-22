"""Independent finite checks for the audit of n-e65148a071 (stdlib only).

Written from the note's statements, not from any author code.

Part A (Step 0, set inclusion): for the shortcut map T(n) = n/2 or (3n+1)/2, every x in a range, every target t in
(2H(x), 2H(x)+W] and every start N <= NMAX whose T-orbit visits t: N > x, and for odd N the Syracuse first passage
below x equals Pass_x(t'') (t'' = odd part of t, Pass_x(m) = m if m <= x); for even N = 2^b N' (N' odd) either N'
is a visitor or N lies on the chain {2^j t'' >= t}.
Negative control A': the standard Collatz map C(n) = n/2 or 3n+1 with the same threshold 2H(x) (expected to fail,
since 3o+1 > 2H for o in U_x near H); and C with threshold 3H(x)+1 (expected to pass).

Part B (Step 1 shape): exhaustive odd N in [2^K, 2^(K+1)), max_q P(Pass_x(N) = q) * x for several x.
Control B': the highway toy f(n) = n - 1 (no divergent orbit, H(x) = x): atom at q = x is 1 (Step 1 must fail).
Control B'': 3x+5 shortcut map: targets of high visit density are cycle points, all in the orbit union of small
starts; the max visit density over t > 2H5(x) is reported.
"""

from __future__ import annotations

import sys
from collections import defaultdict


def syr_sup(x: int, step) -> int:
    """sup of the Syracuse-type orbit values (odd values only) of odd p <= x, for the 3n+k map given by step."""
    best = 0
    for p in range(1, x + 1, 2):
        n = p
        seen: set[int] = set()
        while n not in seen:
            seen.add(n)
            best = max(best, n)
            n = step(n)
    return best


def syr(n: int, k: int = 1) -> int:
    m = 3 * n + k
    while m % 2 == 0:
        m //= 2
    return m


def T(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def C(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def orbit(n: int, f) -> list[int]:
    out = []
    while True:
        out.append(n)
        if n == 1:
            return out
        n = f(n)


def odd_part(t: int) -> int:
    while t % 2 == 0:
        t //= 2
    return t


def pass_syr(m: int, x: int) -> int:
    while m > x:
        m = syr(m)
    return m


def part_a(f, name: str, thresh, xs, W: int, NMAX: int) -> int:
    visitors: dict[int, list[int]] = defaultdict(list)
    for N in range(1, NMAX + 1):
        for v in set(orbit(N, f)):
            visitors[v].append(N)
    bad = 0
    first_witness = None
    for x in xs:
        H = syr_sup(x, syr)
        lo = thresh(H)
        for t in range(lo + 1, lo + W + 1):
            tt = odd_part(t)
            q = pass_syr(tt, x)
            vis = set(visitors.get(t, []))
            for N in vis:
                ok = N > x
                if ok and N % 2 == 1:
                    ok = pass_syr(N, x) == q
                elif ok:
                    Np = odd_part(N)
                    ok = (Np in vis) or (Np == tt and N >= t)
                if not ok:
                    bad += 1
                    if first_witness is None:
                        first_witness = (x, H, t, N)
    print(f"A[{name}] xs={xs[0]}..{xs[-1]} W={W} NMAX={NMAX}: violations={bad} first={first_witness}")
    return bad


def part_b(K: int, xs) -> None:
    lo, hi = 2**K + 1, 2 ** (K + 1)
    tot = (hi - lo) // 2 + 1
    for x in xs:
        cnt: dict[int, int] = defaultdict(int)
        for N in range(lo, hi, 2):
            cnt[pass_syr(N, x)] += 1
        q, c = max(cnt.items(), key=lambda kv: kv[1])
        print(f"B x={x}: classes={len(cnt)} max atom={c / tot:.5f} at q={q}, max*x={c / tot * x:.2f}")


def part_b_toy(x: int, NMAX: int) -> None:
    # highway toy f(n) = n-1 (n >= 2), f(1) = 1: first passage below x of every n > x is x.
    cnt: dict[int, int] = defaultdict(int)
    for N in range(x + 1, NMAX + 1):
        n = N
        while n > x:
            n -= 1
        cnt[n] += 1
    q, c = max(cnt.items(), key=lambda kv: kv[1])
    print(f"B'[n-1 toy] x={x}: H(x)=x, target t=2x+1 visited by all n>=t (density 1); max atom={c / (NMAX - x):.3f} at q={q}")


def part_b_35(K: int, xs) -> None:
    def T5(n: int) -> int:
        return n // 2 if n % 2 == 0 else (3 * n + 5) // 2

    lo, hi = 2**K, 2 ** (K + 1)
    vis: dict[int, int] = defaultdict(int)
    for N in range(lo, hi):
        n, seen = N, set()
        while n not in seen:
            seen.add(n)
            n = T5(n)
        for v in seen:
            vis[v] += 1
    tot = hi - lo
    top = sorted(vis.items(), key=lambda kv: -kv[1])[:6]
    print("B''[3x+5] top visit densities (starts in [2^%d,2^%d)):" % (K, K + 1),
          [(v, round(c / tot, 3)) for v, c in top])
    for x in xs:
        H5 = 0
        for p in range(1, x + 1):
            n, seen = p, set()
            while n not in seen:
                seen.add(n)
                H5 = max(H5, n)
                n = T5(n)
        cands = [(c / tot, v) for v, c in vis.items() if 2 * H5 < v < lo]
        m = max(cands) if cands else (0.0, None)
        print(f"B''[3x+5] x={x}: H5(x)={H5}  max density of t in (2H5, 2^{K}) = {m[0]:.4f} at t={m[1]}")


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    xs = list(range(3, 120))
    if which in ("a", "all"):
        part_a(T, "T, t>2H", lambda H: 2 * H, xs, 300, 2**15)
        part_a(C, "C (mutated: standard map), t>2H", lambda H: 2 * H, xs, 300, 2**15)
        part_a(C, "C, t>3H+1", lambda H: 3 * H + 1, xs, 300, 2**15)
    if which in ("b", "all"):
        part_b(20, [2**6, 2**8, 2**10, 2**12, 2**14])
        part_b_toy(1000, 100000)
        part_b_35(18, [8, 64, 512])
