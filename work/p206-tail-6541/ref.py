"""Stdlib reference for tail.c (Pandoro206, backlog #423).

World x -> (3x + d) / 2^{v2(3x+d)}, d > 0 odd. Per odd start x0: orbit minimum Sigma(x0) (start
included), first-drop index (first i >= 1 with x_i < x0, else -1), cycle minimum and cycle length.
Written independently of tail.c: plain list of visited points with a dict for cycle detection
(no Brent), so it shares no control flow with the C version. Same output format:
    x status first_drop sigma cycle_min lam steps
'steps' is not compared (the C counts Brent steps); the other fields must match exactly.
"""

from __future__ import annotations

import math
import sys

LIMIT = 1 << 126


def odd_step(x: int, d: int) -> int:
    y = 3 * x + d
    return y >> ((y & -y).bit_length() - 1)


def fate(x0: int, d: int, term: bool = False) -> tuple[str, int, int | None, int | None, int | None]:
    seen: dict[int, int] = {x0: 0}
    orbit = [x0]
    x = x0
    first_drop = -1
    while True:
        x = odd_step(x, d)
        if x > LIMIT:
            return "overflow", first_drop, None, None, None
        i = len(orbit)
        if first_drop < 0 and x < x0:
            first_drop = i
            if term:
                return "drop", first_drop, None, None, None
        if x in seen:
            j = seen[x]
            cyc = orbit[j:]
            return "ok", first_drop, min(orbit), min(cyc), len(cyc)
        seen[x] = i
        orbit.append(x)


def admissible(x: int, d: int) -> bool:
    return x % 2 == 1 and math.gcd(x, d) == 1


def main(argv: list[str]) -> int:
    d, mode, lo, hi = int(argv[1]), argv[2], int(argv[3]), int(argv[4])
    for x in range(lo | 1, hi + 1, 2):
        if not admissible(x, d):
            continue
        st, fd, sg, cm, lam = fate(x, d, mode == "term")
        tail = " ".join("-" if v is None else str(v) for v in (sg, cm, lam))
        print(f"{x} {st} {fd} {tail}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
