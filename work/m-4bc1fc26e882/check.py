#!/usr/bin/env python3
"""Finite checks for part m-4bc1fc26e882 (Dingus169). Stdlib only, written from the Lean
definitions (errors, RelativeAt, matchPrefix, missBlock, stayBit) and the paper statements,
not from anyone's code. Bounds fixed in advance:
  A  converse with a free cap, 3x+1, k = 5..14 exhaustive; one replay of late.md's k = 18 row.
  B  broken input: escape planted at 8 (T(2^a) = 2^(a+1), a >= 3), k = 8..12, four caps.
  C  pair merger F_m(c) in 3x+1, 3x-1, 3x+5 for m = 8, 12, 16 and offsets 1, 5.
Finite checks do not prove the universal statements.
"""
from __future__ import annotations

import sys


def t_plus(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def t_esc(x: int) -> int:
    if x >= 8 and x & (x - 1) == 0:
        return 2 * x
    return t_plus(x)


def first_exit(step, x: int, cap: int, limit: int) -> int | None:
    """Least i with step^i(x) > cap, None if the orbit enters {1, 2, 4} first."""
    i = 0
    while x <= cap:
        if x in (1, 2, 4):
            return None
        x = step(x)
        i += 1
        if i > limit:
            raise RuntimeError("step limit")
    return i


def peak(x: int) -> int:
    m = x
    while x != 1:
        x = t_plus(x)
        m = max(m, x)
    return m


def mult(x: int, big_x: int, n: int) -> int:
    """Number of (i, j), i < X, j < N with X + i + j = x (the Lean `errors` multiplicity)."""
    s = x - big_x
    return min(s, n - 1) - max(0, s - (big_x - 1)) + 1


def late_counts(step, k: int, cap: int, deadlines: tuple[int, ...]) -> tuple[int, list[int], int | None]:
    """(cells with exit by k, cells with finite exit after c*k for c in deadlines, least late x)."""
    big_x = 1 << k
    n = big_x // 32
    early = 0
    after = [0] * len(deadlines)
    witness = None
    for x in range(big_x, 2 * big_x + n - 1):
        tau = first_exit(step, x, cap, 10**6)
        if tau is None:
            continue
        w = mult(x, big_x, n)
        if tau <= k:
            early += w
        for idx, c in enumerate(deadlines):
            if tau > c * k:
                after[idx] += w
        if tau > k and witness is None:
            witness = x
    return early, after, witness


def part_a() -> bool:
    ok = True
    print("A. converse with a free cap (3x+1). late = cells with k < tau_L < infinity")
    print("k  L*=max(3X, max peak on window)  late(L*)  late(3X)  XN")
    for k in range(5, 15):
        big_x = 1 << k
        n = big_x // 32
        cap_star = max(3 * big_x, max(peak(x) for x in range(big_x, 2 * big_x + n - 1)))
        _, a_star, _ = late_counts(t_plus, k, cap_star, (1,))
        e_star, _, _ = late_counts(t_plus, k, cap_star, (1,))
        _, a_3x, _ = late_counts(t_plus, k, 3 * big_x, (1,))
        ok &= a_star[0] == 0 and e_star == 0
        print(k, cap_star, a_star[0], a_3x[0], big_x * n)
    k = 18
    early, after, _ = late_counts(t_plus, k, 3 << k, (1, 4, 6))
    want = (820017931, [55963086, 122880, 0])
    print("k=18, L=3X: by k", early, "after k, 4k, 6k", after, "| late.md table", want)
    ok &= (early, after) == want
    return ok


def part_b() -> bool:
    ok = True
    print("B. broken input: escape planted at 8. late(L)/XN must stay positive at every cap")
    print("k  cap  late/XN  least late x")
    for k in range(8, 13):
        big_x = 1 << k
        n = big_x // 32
        for name, cap in (("3X", 3 * big_x), ("64X", 64 * big_x), ("X^2", big_x**2), ("X^4", big_x**4)):
            _, after, wit = late_counts(t_esc, k, cap, (1,))
            frac = after[0] / (big_x * n)
            ok &= after[0] > 0
            print(k, name, f"{frac:.4f}", wit)
    return ok


def unmerged(q: int, d: int, m: int, c: int) -> float:
    """Fraction of n mod 2^m with T^i(n) != T^i(n+c) for all i <= m, T odd branch (q x + d)/2."""
    def step(x: int) -> int:
        return x // 2 if x % 2 == 0 else (q * x + d) // 2
    bad = 0
    for a in range(1 << m):
        x, y = a + (1 << m), a + (1 << m) + c  # same residues, positive representatives
        for _ in range(m):
            x, y = step(x), step(y)
            if x == y:
                break
        else:
            bad += 1
    return bad / (1 << m)


def part_c() -> bool:
    ok = True
    print("C. unmerged fraction F_m(c) (equal iterates at a common time, m steps)")
    print("world  c  m=8  m=12  m=16  sqrt(16)*F_16")
    for name, q, d in (("3x+1", 3, 1), ("3x-1", 3, -1), ("3x+5", 3, 5)):
        for c in (1, 5):
            f = [unmerged(q, d, m, c) for m in (8, 12, 16)]
            print(name, c, " ".join(f"{v:.4f}" for v in f), f"{4 * f[2]:.3f}")
            if name == "3x+5" and c == 1:
                ok &= f == [1.0, 1.0, 1.0]
            else:
                ok &= f[2] < f[0] < 1.0
    return ok


if __name__ == "__main__":
    res = [part_a(), part_b(), part_c()]
    print("PASS" if all(res) else "FAIL", res)
    sys.exit(0 if all(res) else 1)
