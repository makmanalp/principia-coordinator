"""Catalogue-free census of H2 pair merges (stdlib reference).

Owner O(v) = 2098 + 2304 v, X(v) = 665 + 729 v, T = shortcut map.
A *pair merge* u -> v at time t >= 1 is
   lower:   T^t(X(u)) = X(v)        and T^t(9X(u)-10) = 9X(v)-10, or
   swapped: T^t(X(u)) = 9X(v)-10    and T^t(9X(u)-10) = X(v).
qa, qb = odd steps of the two arms.  "uniform" = the slope condition of a cell
(lower: qa = qb; swapped: qa = qb + 4); "affordable" = donor slope <= owner slope
(lower: 2^t <= 3^qa; swapped: 2^t <= 3^(qa-2)).
Every affordable aligned single-ticket H2 cell containing a natural v yields such a
merge with u < v (see NOTE.md); registration is NOT tested here, so this is a superset.

usage: census.py U    -> all merges with donor u < U (any v), one line each.
"""
from __future__ import annotations

import sys


def census(U: int) -> list[tuple[int, int, str, int, int, int, bool, bool]]:
    out = []
    for u in range(U):
        a = 665 + 729 * u
        b = 9 * a - 10
        qa = qb = 0
        t = 0
        while a >= 665:
            if a & 1:
                a = (3 * a + 1) >> 1
                qa += 1
            else:
                a >>= 1
            if b & 1:
                b = (3 * b + 1) >> 1
                qb += 1
            else:
                b >>= 1
            t += 1
            if b == 9 * a - 10 and a % 729 == 665:
                v = (a - 665) // 729
                uni = qa == qb
                out.append((u, t, "lower", v, qa, qb, uni, uni and 2**t <= 3**qa))
            elif a == 9 * b - 10 and b % 729 == 665:
                v = (b - 665) // 729
                uni = qa == qb + 4
                out.append((u, t, "swapped", v, qa, qb, uni, uni and 2**t <= 3 ** (qa - 2)))
    return out


if __name__ == "__main__":
    U = int(sys.argv[1])
    res = census(U)
    for r in res:
        print(*r)
    print("# donors u <", U, "merges", len(res), "affordable", sum(r[7] for r in res),
          "non-uniform", sum(not r[6] for r in res))
