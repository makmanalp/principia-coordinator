"""Check svenullrich's two witnesses (chat eea947cf): x is the unique least-price unit at depth m above the common
hit Z = S^m x, 4x+3 lands on Z after m odd steps with 2 more halvings, incoming digit and finite F through Z.

Exact reverse minima: ancestors satisfy 3x+1 = 2^e y (e >= 1), so the excess (halvings - depth) never decreases
going up; keeping every node of excess <= Ecap is exact at each depth whose least excess is <= Ecap.
Computed, stdlib; nothing Lean-checked.  Usage: python3 -I witness.py
"""

from __future__ import annotations

from fractions import Fraction


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def S(x: int) -> tuple[int, int]:
    a = 3 * x + 1
    e = v2(a)
    return a >> e, e


def rows(N: int, Ecap: int, Dmax: int) -> tuple[list[int], list[list[int]], list[int]]:
    level, L, M, T = {N: 0}, [0], [[N]], [1]
    for r in range(Dmax):
        nxt: dict[int, int] = {}
        for y, h in level.items():
            if y % 3 == 0:
                continue
            e = 1 if y % 3 == 2 else 2
            while h + e - (r + 1) <= Ecap:
                nxt[((y << e) - 1) // 3] = h + e
                e += 2
        u = [(h, x) for x, h in nxt.items() if x % 3]
        lm = min(h for h, _ in u)
        assert lm - (r + 1) <= Ecap  # exactness
        L.append(lm)
        M.append(sorted(x for h, x in u if h == lm))
        T.append(sum(1 for h in nxt.values() if h == lm))
        level = nxt
    return L, M, T


def check(x: int, m: int) -> None:
    z, hx, y, hy = x, 0, 4 * x + 3, 0
    for _ in range(m):
        z, e = S(z)
        hx += e
        y, f = S(y)
        hy += f
    assert y == z and hy == hx + 2
    L, M, T = rows(z, 12, m + 1)
    F = sum(
        (Fraction(2 ** (L[m] - L[m - r]), 3 ** (r + 1)) for r in range(m + 1)),
        Fraction(0),
    )
    digits = [L[m - r] - L[m - r - 1] for r in range(m)]
    print(
        f"x={x} (mod 9: {x % 9}) common hit Z={z} at m={m}: least price {L[m]} = halvings of x {hx}; "
        f"minima {M[m]}; points at that price {T[m]}; incoming d={L[m + 1] - L[m]}; "
        f"forward digits {digits}; F through Z = {F} = {float(F):.4f}"
    )


if __name__ == "__main__":
    check(168991, 10)
    check(2531839, 14)
    # negative control: Sven's (A) witness is a collision but NOT a minimum in the root-1 tree (min there is 175)
    # (see collide.py output); mutated input x+2 must fail the collision test
    try:
        check(168991 + 2, 10)
    except AssertionError:
        print(
            "control: x=168993 rejected (4x+3 does not land on S^10 x with +2 halvings)"
        )
