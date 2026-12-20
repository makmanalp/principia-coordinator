"""Sign-blind 2-adic rule: g(x) = 1 iff the parity vector of x under T_d descends formally within
L(x) = ceil(c * log2 x) steps, i.e. 3^t < 2^i for some i <= L (t = odd steps among the first i).
It reads only the first L parity bits of x (a 2-adic quantity) and transcribes verbatim to every world
3x+d, so by the n -> -n constraint (n-15ddb06585) no sign-blind argument can certify it; the harness shows the
transcription failing in 3x-1.  Param c (default 1.0)."""

from __future__ import annotations

import math
from typing import Any

NAME = "descent"
LOG3 = math.log2(3)


def g(x: int, ctx: Any) -> int:
    if x < 2:
        return 1
    c = float(ctx.params.get("c", "1.0"))
    big_l = math.ceil(c * math.log2(x))
    y, t = x, 0
    for i in range(1, big_l + 1):
        if y % 2:
            t += 1
            y = (3 * y + ctx.d) // 2
        else:
            y //= 2
        if t * LOG3 < i:
            return 1
    return 0
