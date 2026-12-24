"""Independent float evaluation of the row inequality (A') on a grid of x = log_3 K (no intervals, no
x_max bookkeeping): for each x take the least window W with 3^N >= 2 D_0 and the best recent length R
and exponent plan, and report the last x at which the inequality still holds (i.e. no contradiction).
Constants are recomputed here from cert.json with math.log.  `python3 -I crosscheck75.py cert.json [--mixed]`
"""
from __future__ import annotations

import json
import math
import sys

d = json.load(open(sys.argv[1]))
MIXED = "--mixed" in sys.argv
a = math.log2(3)
phi = (8 - 5 * a) / (2 * a - 3)
l3 = lambda v: math.log(v) / math.log(3)  # noqa: E731
lam = {}
for p in (4, 5, 6):
    w = {k: (l3(int(d[str(p)]["N" + k])) - d[str(p)]["scale_exp"] * l3(10)) / 2 for k in ("55", "57", "75")}
    lam[p] = (1 - 2 * phi) * w["55"] + phi * (w["57"] + w["75"])
ends = (1 - phi) * l3(93615) + phi * l3(7395585)
alpha = 0.4
base = (2 / 3) * math.log(2)
c = lambda mu: ((1 + mu) * math.log(1 + mu) - mu * math.log(mu)) / math.log(3) if mu > 1e-300 else 0.0  # noqa: E731


def gap(x: float) -> float:
    """max over (R, plan) of LHS - RHS for the least admissible window; > 0 means K = 3^x is excluded."""
    need = (1 + alpha) * x + l3(2 * base)
    W = 2
    while 5 * W + 2 * math.floor(W * phi) < need:
        W += 1
    best = -1e9
    r0 = (2 * W + 5) // 7
    for R in range(max(2, r0 - 6), r0 + 7):
        pairs, need2 = R - 1, 2 * (W - R)
        if MIXED:
            if need2 <= 4 * pairs:
                main = pairs * lam[4]
            elif need2 <= 5 * pairs:
                n5 = need2 - 4 * pairs
                main = n5 * lam[5] + (pairs - n5) * lam[4]
            elif need2 <= 6 * pairs:
                n6 = need2 - 5 * pairs
                main = n6 * lam[6] + (pairs - n6) * lam[5]
            else:
                continue
        else:
            if need2 > 5 * pairs:
                continue
            main = pairs * lam[5]
        k = 5 * R + 2 * math.floor(R * phi)
        q = sum(c(b * base / (2 * a - 3) * 3 ** (alpha * x - k)) for b in (3, 21))
        best = max(best, x + l3(2 * a - 3) - l3(W + 2) - q - ends - main)
    return best


last_fail = None
x = 1500.0
while x < 9000:
    if gap(x) <= 0:
        last_fail = x
    x += 0.25
print("mixed" if MIXED else "uniform", "last x on the grid with no contradiction:", last_fail,
      "log10 K =", round(last_fail * math.log10(3), 2))
