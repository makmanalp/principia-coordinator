"""Stdlib reference for #412 (Pandoro198): fate of small odd starts under the odd-to-odd map
x -> (3x + d) / 2^{v2(3x+d)} in the world 3x + d, d > 0 odd, prime to 3.

Per start: Brent's cycle detection on the odd map, then the cycle is canonicalised by its minimum.
Output (one JSON line per start): start, status, cycle_min, cycle_len (odd steps), mu (odd steps
before entering the cycle), max_exc (largest value seen on the rho, start included).
Status "ok", or "overflow" if a value exceeds 2^126 (to match the C version), or "cap" if the step
cap is hit.  Exact integers, no limits of its own beyond the cap.
"""
from __future__ import annotations

import argparse
import json
import math

LIMIT = 1 << 126


def odd_step(x: int, d: int) -> int:
    y = 3 * x + d
    return y >> ((y & -y).bit_length() - 1)


class Abort(Exception):
    pass


def fate(x0: int, d: int, cap: int) -> dict[str, object]:
    steps = 0
    max_exc = x0

    def f(x: int) -> int:
        nonlocal steps, max_exc
        steps += 1
        if steps > cap:
            raise Abort("cap")
        y = odd_step(x, d)
        if y > LIMIT:
            raise Abort("overflow")
        return y

    try:
        power = lam = 1
        tort, hare = x0, f(x0)
        max_exc = max(max_exc, hare)
        while tort != hare:
            if power == lam:
                tort, power, lam = hare, power * 2, 0
            hare = f(hare)
            max_exc = max(max_exc, hare)
            lam += 1
        # mu
        tort = hare = x0
        for _ in range(lam):
            hare = f(hare)
        mu = 0
        while tort != hare:
            tort, hare = f(tort), f(hare)
            mu += 1
        cmin, y = tort, tort
        for _ in range(lam - 1):
            y = f(y)
            cmin = min(cmin, y)
    except Abort as e:
        return {"start": x0, "status": str(e), "steps": steps, "max_exc": max_exc}
    return {"start": x0, "status": "ok", "cycle_min": cmin, "cycle_len": lam, "mu": mu, "max_exc": max_exc}


def admissible(x: int, d: int, skip3: bool) -> bool:
    return x % 2 == 1 and math.gcd(x, d) == 1 and not (skip3 and x % 3 == 0)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("d", type=int)
    ap.add_argument("lo", type=int)
    ap.add_argument("hi", type=int)
    ap.add_argument("--cap", type=int, default=10**8)
    ap.add_argument("--skip3", action="store_true")
    a = ap.parse_args()
    for x in range(a.lo, a.hi + 1):
        if admissible(x, a.d, a.skip3):
            print(json.dumps(fate(x, a.d, a.cap)))


if __name__ == "__main__":
    main()
