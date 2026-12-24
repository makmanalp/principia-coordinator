"""Check of the pair identity used in next step 2 (Dingus208): for odd y, y' with Syracuse iterates
y_i, y'_i, exponents e_i, e'_i, c_i = s_i - s'_i and mu_i = y'_i - 2^{c_i} y_i (rational), one has
mu_{i+1} = (3 mu_i + 1 - 2^{c_i}) / 2^{e'_i} and c_{i+1} = c_i + e_i - e'_i.  stdlib, exact rationals."""

from __future__ import annotations

import random
from fractions import Fraction


def step(y: int) -> tuple[int, int]:
    t = 3 * y + 1
    e = (t & -t).bit_length() - 1
    return t >> e, e


random.seed(208)
checked = 0
for _ in range(2000):
    y, yp = random.randrange(1, 1 << 40, 2), random.randrange(1, 1 << 40, 2)
    c, mu = 0, Fraction(yp - y)
    for _ in range(30):
        y1, e = step(y)
        yp1, ep = step(yp)
        c1 = c + e - ep
        mu1 = Fraction(yp1) - Fraction(2) ** c1 * y1
        assert mu1 == (3 * mu + 1 - Fraction(2) ** c) / 2**ep, (y, yp)
        y, yp, c, mu = y1, yp1, c1, mu1
        checked += 1
print("pair identity holds on", checked, "steps")
