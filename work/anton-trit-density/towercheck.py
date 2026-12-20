"""Check anton's n-cb336ac6dc 'same cell => y'+1 = 2^d (y+1)' on exact data.

For x = 1 + 3^i z (z a unit mod 3^r), aperture tau, last r reversed gaps all 1:
origin y passes iff V = S^i y has 2^k <= V < tau 2^k, m = k + E_y(i), 2^(m+r) < 3^(i+r)
(price after r ones < 1) and Y = y + 2^m z admits r reversed ones, i.e. Y = -1 mod 3^r
(the ones-word residue sum_j 3^(j-1) 2^-j = -1 in Z_3, checked below).
"""

from __future__ import annotations

import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tritdensity import odd_step  # noqa: E402


def ones_residue(r: int) -> int:
    M = 3**r
    return sum(3 ** (j - 1) * pow(2, -j, M) for j in range(1, r + 1)) % M


def main() -> None:
    cells = multi = viol = 0
    examples: list[str] = []
    for r in range(3, 10):
        M = 3**r
        assert ones_residue(r) == M - 1
        for tau in (Fraction(2), Fraction(3, 2), Fraction(9, 8)):
            ybound = int(tau * Fraction(3, 2) ** r) + 1
            for i in range(1, 61):
                orig = []
                for y in range(1, ybound + 1, 2):
                    v, e = y, 0
                    for _ in range(i):
                        v, f = odd_step(v, 1)
                        e += f
                    k = v.bit_length() - 1
                    if not (v < tau * 2**k):
                        continue
                    m = k + e
                    if (1 << (m + r)) >= 3 ** (i + r):
                        continue
                    orig.append((m, y))
                by_z: dict[int, list[tuple[int, int]]] = {}
                for m, y in orig:
                    # z with y + 2^m z = -1 mod 3^r (unique, unit iff y+1 is a unit)
                    z = (-1 - y) * pow(2, -m, M) % M
                    if z % 3 == 0:
                        continue
                    by_z.setdefault(z, []).append((m, y))
                for z, lst in by_z.items():
                    cells += 1
                    if len(lst) > 1:
                        multi += 1
                        lst.sort()
                        m0, y0 = lst[0]
                        for m1, y1 in lst[1:]:
                            if y1 + 1 != 2 ** (m1 - m0) * (y0 + 1):
                                viol += 1
                        if len(examples) < 6:
                            examples.append(f"r={r} tau={tau} i={i} z={z}: {lst}")
    print(f"passing cells (i<=60, 3<=r<=9, tau in 2,3/2,9/8): {cells}; with >1 origin: {multi}; violations of y'+1=2^d(y+1): {viol}")
    for ex in examples:
        print("  ", ex)


if __name__ == "__main__":
    main()
