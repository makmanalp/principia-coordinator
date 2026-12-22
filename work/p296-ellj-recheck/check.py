"""Pandoro296: guard constants and the guarded-arm density of D (n-230aa88a72 section 4).

stdlib only. Written from the statements, not from vguard.py.
A: lambda_a, lambda'_a for the arms z = 2^a n + 1 and z + 1 (prefix words of 1 and 2), two-arm and one-arm
   guard bounds, and T^a(z) = 3^p n + T^a(1) checked on random n.
B: exhaustive guarded fraction at a = 7, all n mod 2^s, s = 0..S (guard: both arms' slope <= 3/2 at every step
   <= d = a + s), against the two-arm bound 1 - (l + l')/(3/2).
C: negative control: a mutated bound (one arm only, lambda'_a) must be rejected; witness printed.
P: planted3 control (T(n) = 2n when 3 | n, shortcut otherwise; slope multiplier 2 on the planted branch):
   the divergent set D = 3Z has density 1/3, yet no guarded pair has an arm in D.
"""

from __future__ import annotations

import random
import sys
from fractions import Fraction


def t_step(x: int) -> int:
    return (3 * x + 1) // 2 if x & 1 else x // 2


def prefix_slope(start: int, a: int) -> tuple[Fraction, int]:
    """Slope 3^p/2^a and odd count p of the first a shortcut steps of `start`."""
    p, x = 0, start
    for _ in range(a):
        p += x & 1
        x = t_step(x)
    return Fraction(3**p, 2**a), p


def part_a() -> None:
    print("A: guard constants (arms z = 2^a n + 1, z + 1)")
    print("   a   lambda_a     lambda'_a    two-arm g>=   one-arm (z) g>=")
    rng = random.Random(296)
    for a in (3, 5, 7, 9, 15, 31, 127):
        l1, p1 = prefix_slope(1, a)
        l2, p2 = prefix_slope(2, a)
        for _ in range(200):  # T^a(2^a n + r) = 3^p n + T^a(r), r = 1, 2
            n = rng.randrange(1, 2**40)
            for r, p in ((1, p1), (2, p2)):
                x = 2**a * n + r
                y = r
                for _ in range(a):
                    x, y = t_step(x), t_step(y)
                assert x == 3**p * n + y, (a, n, r)
        g2 = 1 - (l1 + l2) / Fraction(3, 2)
        g1 = 1 - l1 / Fraction(3, 2)
        print(
            f"  {a:3d}  {float(l1):.6g}  {float(l2):.6g}  {float(g2):.6f}  {float(g1):.6f}"
            + ("   (exact %s, %s, g2 = %s)" % (l1, l2, g2) if a <= 9 else "")
        )


def guarded(z: int, d: int, planted: bool = False) -> bool:
    """Slope stays <= 3/2 at every step 1..d (planted: 3 | x gives x -> 2x, multiplier 2)."""
    num, den, x = 1, 1, z  # slope = num/den
    for _ in range(d):
        if planted and x % 3 == 0:
            num, x = num * 2, 2 * x
        elif x & 1:
            num, den, x = num * 3, den * 2, (3 * x + 1) // 2
        else:
            den, x = den * 2, x // 2
        if 2 * num > 3 * den:
            return False
    return True


def part_b(a: int, smax: int) -> list[tuple[int, float]]:
    l1, _ = prefix_slope(1, a)
    l2, _ = prefix_slope(2, a)
    g2 = float(1 - (l1 + l2) / Fraction(3, 2))
    print(f"B: exhaustive guarded fraction, a = {a}, bound two-arm {g2:.4f}")
    rows = []
    for s in range(0, smax + 1):
        d = a + s
        cnt = sum(
            1
            for n in range(2**s)
            if guarded(2**a * n + 1, d) and guarded(2**a * n + 2, d)
        )
        frac = cnt / 2**s
        rows.append((s, frac))
        flag = "ok" if frac >= g2 else "VIOLATION"
        print(f"   s={s:2d} d={d:2d}  guarded {frac:.6f}  {flag}")
    return rows


def part_c(a: int, rows: list[tuple[int, float]]) -> None:
    l2, _ = prefix_slope(2, a)
    bad = float(1 - l2 / Fraction(3, 2))  # drops the arm z, keeps z + 1 only
    wit = [(s, f) for s, f in rows if f < bad]
    print(
        f"C: mutated bound 1 - lambda'_a/(3/2) = {bad:.4f}: "
        + (
            f"REJECTED, witness s={wit[0][0]} guarded {wit[0][1]:.6f} < {bad:.4f}"
            if wit
            else "not rejected"
        )
    )


def part_p(a: int, s: int) -> None:
    d = a + s
    tot = guard = ind = guard_ind = 0
    for n in range(3 * 2**s):  # classes mod 3 * 2^s
        z = 2**a * n + 1
        in_d = (
            z % 3 == 0 or (z + 1) % 3 == 0
        )  # planted3: D = 3Z (3 does not divide a non-multiple's image)
        g = guarded(z, d, True) and guarded(z + 1, d, True)
        tot += 1
        guard += g
        ind += in_d
        guard_ind += g and in_d
    # D = 3Z is closed: a non-multiple of 3 never maps into 3Z (3x+1, x/2 keep 3 | x false)
    for x in range(1, 3000):
        if x % 3:
            y = x
            for _ in range(200):
                y = 2 * y if y % 3 == 0 else t_step(y)
                assert y % 3, x
    print(
        f"P: planted3, a = {a}, d = {d}: pairs {tot}, arm in D {ind / tot:.4f}, guarded {guard / tot:.4f}, "
        f"guarded with arm in D {guard_ind}"
    )


if __name__ == "__main__":
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    part_a()
    rows = part_b(7, smax)
    part_c(7, rows)
    part_p(7, 12)
