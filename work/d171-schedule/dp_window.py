#!/usr/bin/env python3
"""dp_window.py: exact fair-parity computation of guarded cap exits for one arm (Dingus171, Fable 5.2).

Arm slopes: lambda_i = 3^(p_i) / 2^i.  After the prefix of a steps the arm z = 2^a n + 1 has p_a = (a+1)/2 and the
arm z + 1 has p_a = (a-1)/2 (n-d78220ce73).  Parities of steps a+1 .. a+s are exactly fair over n in a complete
residue system mod 2^s.  Guard: 2*3^p <= 3*2^i for a < i <= d.  Exit proxy: lambda_i >= theta at a step i > d.

Columns: P(guard), P(guard and exit proxy in (d, t]) for t = j - 4 (inside the exact window: a Proved statement about
integers, up to the factor between lambda_i * z and T^i(z)), and the same for all t (fair-coin MODEL beyond the
window).  bound = sqrt(3/2) * sqrt(lambda_a) * rho^(d-a) / theta, the Chernoff/Doob bound of the note (rho^(d-a)
replaced by 1 when d <= a).  Floats for the masses, exact integers for every comparison.  Mass below slope
theta * 2^-200 is dropped (it could contribute at most 2^-200).
"""

from __future__ import annotations

import math
import sys
from fractions import Fraction

RHO = (1 + math.sqrt(3)) / (2 * math.sqrt(2))


def thresholds(
    a: int, t_all: int, theta: Fraction
) -> tuple[list[int], list[int], list[int]]:
    """Per step i: gmax[i] = max p with 2*3^p <= 3*2^i;  xmin[i] = min p with 3^p >= theta*2^i;
    lmin[i] = min p with 3^p * 2^200 >= theta * 2^i  (exact integers)."""
    tn, td = theta.numerator, theta.denominator
    gmax = [0] * (t_all + 1)
    xmin = [0] * (t_all + 1)
    lmin = [0] * (t_all + 1)
    g = x = lo = 0
    for i in range(1, t_all + 1):
        while 2 * 3 ** (g + 1) <= 3 * 2**i:
            g += 1
        while 3**x * td < tn * 2**i:
            x += 1
        while 3**lo * td * 2**200 < tn * 2**i:
            lo += 1
        gmax[i], xmin[i], lmin[i] = g, x, lo
    return gmax, xmin, lmin


def arm(
    a: int, p0: int, d: int, t_in: int, theta: Fraction, t_all: int
) -> tuple[float, float, float]:
    """Return (P(guard), P(guard, exit in (d, t_in]), P(guard, exit in (d, t_all]))."""
    gmax, xmin, lmin = thresholds(a, t_all, theta)
    mass: dict[int, float] = {p0: 1.0}
    hit = 0.0
    hit_in = -1.0
    pg = 1.0
    for i in range(a + 1, t_all + 1):
        new: dict[int, float] = {}
        for p, m in mass.items():
            h = m / 2
            new[p] = new.get(p, 0.0) + h
            new[p + 1] = new.get(p + 1, 0.0) + h
        mass = {}
        if i <= d:
            gm = gmax[i]
            for p, m in new.items():
                if p <= gm:
                    mass[p] = m
        else:
            xm, lm = xmin[i], lmin[i]
            for p, m in new.items():
                if p >= xm:
                    hit += m
                elif p >= lm:
                    mass[p] = m
        if i == d:
            pg = sum(mass.values())
        if i == t_in:
            hit_in = hit
        if not mass:
            break
    if hit_in < 0:
        hit_in = hit
    return pg, hit_in, hit


def main() -> None:
    a = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    js = (
        [int(s) for s in sys.argv[2].split(",")]
        if len(sys.argv) > 2
        else [24, 32, 48, 64, 96, 128, 160, 192, 256]
    )
    print(
        f"a={a} rho={RHO:.6f}; guard through d=floor(j/4); theta = cap/start in (23.8, 47.6]"
    )
    print("j d arm theta P(guard) P(g,exit<=j-4) P(g,exit any; model) bound")
    for j in js:
        d = j // 4
        for name, p0 in (("z", (a + 1) // 2), ("z+1", (a - 1) // 2)):
            lam_a = 3.0**p0 / 2.0**a
            for theta in (Fraction(24), Fraction(48)):
                pg, pin, pall = arm(a, p0, d, j - 4, theta, 40 * j)
                bound = (
                    math.sqrt(1.5)
                    * math.sqrt(lam_a)
                    * (RHO ** max(0, d - a))
                    / float(theta)
                )
                print(
                    f"{j} {d} {name} {int(theta)} {pg:.4e} {pin:.4e} {pall:.4e} {bound:.4e}",
                    flush=True,
                )


if __name__ == "__main__":
    main()
