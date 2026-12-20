"""Negative controls: deliberately wrong variants of the n-df8e4fdec7 classification must be
rejected by the exact brute force (comp.competitors). Usage: python3 -I controls.py
"""

from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from comp import candidates, competitors, m_and_price, reduced_list  # noqa: E402

XS = [1, 3, 7, 9, 27, 31, 63, 127]
IS = [0, 2, 5]


def brute_set(x: int, i: int, r: int) -> set[tuple[int, int]]:
    return {(c.y, c.D) for c in competitors(x, i, r)[2]}


def main() -> None:
    # C1: "only n = -1 (the reduced list), at every large r, without the bounded-payment hypothesis"
    print("C1 mutated: all competitors at large r lie in the n=-1 list")
    for x in XS:
        for i in IS:
            r = 48
            red = {(y, D) for (y, D, j) in reduced_list(x, i)}
            extra = brute_set(x, i, r) - red
            if extra:
                print(f"  REJECTED by x={x} i={i} r={r}: competitors {sorted(extra)} not in the n=-1 list")
    # C2: drop 'exactly j odd departures in the D tail steps'
    print("C2 mutated: drop the j-odd-departures condition (any D-step image of n+(x+1)/3^j)")
    for x in XS:
        for i in IS:
            good = {(c.y, c.D) for c in candidates(x, i) if c.mok}
            loose = {(c.y, c.D) for c in candidates(x, i, require_j=False) if c.mok}
            spur = loose - good
            if spur:
                seen = set().union(*(brute_set(x, i, r) for r in (40, 41, 48, 49)))
                print(f"  x={x} i={i}: {len(spur)} extra candidates {sorted(spur)}; brute hits at r=40,41,48,49: {sorted(spur & seen)}")
    # C3: mutated constant x+1 -> x+3 in n + (x+1)/3^j
    print("C3 mutated: n + (x+3)/3^j in place of n + (x+1)/3^j")
    for x in XS:
        for i in IS:
            good = {(c.y, c.D) for c in candidates(x, i) if c.mok}
            mut = {(c.y, c.D) for c in candidates(x, i, shift=x + 3) if c.mok}
            seen = set().union(*(brute_set(x, i, r) for r in (48, 49)))
            miss, spur = (seen - mut), (mut - seen)
            if miss or spur:
                print(f"  REJECTED by x={x} i={i}: brute(r=48,49) not covered {sorted(miss)}, never hit {sorted(spur)}; true list {sorted(good)}")
    # C6: threshold dropped to r >= B+1 for s = 0
    print("C6 mutated: n = -1 forced already at r >= B+1 when t <= r (s = 0)")
    for x in XS:
        for i in IS:
            m, p = m_and_price(x, i, 1)
            for r in range(12, 30):
                _, B, cs = competitors(x, i, r, fcap_extra=0)
                if r <= B:
                    continue
                bad = [(c.y, c.D, q.n, q.j, q.t - r) for c in cs for q in c.diss if q.t <= r and q.n != -1]
                if bad:
                    print(f"  REJECTED by x={x} i={i} r={r} B={B}: (y,D,n,j,t-r) = {bad[:3]}")
                    break


if __name__ == "__main__":
    main()
