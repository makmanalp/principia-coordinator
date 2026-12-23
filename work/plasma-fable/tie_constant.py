#!/usr/bin/env python3
"""L_{d,I} = lim E_fair |D_t|  (Plasma AI, theorem 'The expected number of departures from a tie'),
D_j = d + J_j(y) - J_j(x), y = 3^d x + I, x uniform mod 2^t (fair experiment), absorbed when T^j x = T^j y and D_j = 0.
Monte Carlo with exact integers; stdlib only.  Then the predicted P = erf(L sqrt(gamma/B)) of their
'Permanent disagreement' theorem is compared with the common ratio Pr[f(n) != f(3n)] / (2 Var f) measured in
powers_check.py at B = log2 X.
Usage: python3 -I tie_constant.py [samples]
"""
from __future__ import annotations

import math
import random
import sys

GAMMA = 1 - math.log2(3) / 2


def absD(d: int, shift: int, t: int, rng: random.Random) -> list[int]:
    x = rng.getrandbits(t + 200) | (1 << (t + 199))  # large start, low t bits uniform
    y = 3**d * x + shift
    dd = d
    out = []
    marks = (t // 4, t // 2, t)
    for j in range(1, t + 1):
        if x == y and dd == 0:
            out.extend([0] * (len(marks) - len(out)))
            return out
        px, py = x & 1, y & 1
        x = (3 * x + 1) >> 1 if px else x >> 1
        y = (3 * y + 1) >> 1 if py else y >> 1
        dd += py - px
        if j in marks:
            out.append(abs(dd) if not (x == y and dd == 0) else 0)
    return out


def main() -> None:
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    rng = random.Random(7)
    for d, shift in ((1, 0), (0, 1), (2, 2), (2, -1)):
        t = 400
        acc = [0, 0, 0]
        sq = 0
        for _ in range(n):
            v = absD(d, shift, t, rng)
            for i in range(3):
                acc[i] += v[i]
            sq += v[2] * v[2]
        m = [a / n for a in acc]
        se = math.sqrt(max(sq / n - m[2] ** 2, 0) / n)
        line = f"(d,I)=({d},{shift}): E|D_t| at t=100,200,400: {m[0]:.3f} {m[1]:.3f} {m[2]:.3f} (se {se:.3f})"
        if (d, shift) == (1, 0):
            line += "  predicted P=erf(L sqrt(gamma/B)) at B=31,46,61: " + " ".join(
                f"{math.erf(m[2] * math.sqrt(GAMMA / b)):.3f}" for b in (31, 46, 61))
        print(line, flush=True)


if __name__ == "__main__":
    main()
