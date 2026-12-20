"""Converse check for n-df8e4fdec7: for every listed candidate (m test passed), build the
note's word (back around the cycle of n, then the D tail bits) and test legality at
y + 2^(m-D) z mod 3^r directly and the price 2^(m-D+F) < 3^(i+r), for every r in a range.
Usage: python3 -I conv.py --x 63 --i 5 --rmin 20 --rmax 1200
"""

from __future__ import annotations

import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from comp import candidates, converse_witness  # noqa: E402


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--x", type=int, nargs="+", required=True)
    ap.add_argument("--i", type=int, nargs="+", required=True)
    ap.add_argument("--rmin", type=int, default=10)
    ap.add_argument("--rmax", type=int, default=600)
    a = ap.parse_args()
    for x in a.x:
        for i in a.i:
            for c in candidates(x, i):
                if not c.mok:
                    continue
                illegal = 0
                price_ok: list[int] = []
                for r in range(a.rmin, a.rmax + 1):
                    res = converse_witness(c, x, i, r)
                    if res is None:
                        continue
                    if not res[0]:
                        illegal += 1
                    if res[0] and res[2] >= 0:
                        price_ok.append(r)
                first = price_ok[0] if price_ok else None
                ok_set = set(price_ok)
                fails = [r for r in range(first, a.rmax + 1) if r not in ok_set] if first else []
                fails_after = len(fails) if first else None
                last_fail = fails[-1] if fails else None
                print(f"x={x} i={i} y={c.y} D={c.D} j={c.j} n={c.n}: illegal={illegal} first_ok_r={first} "
                      f"price_fail_after_first={fails_after} last_fail={last_fail}")


if __name__ == "__main__":
    main()
