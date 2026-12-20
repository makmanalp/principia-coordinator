"""Independent brute force of B truncated at depth H, straight from the definition in n-a6511fdf36.

Enumerates (k, c, reversed word f_1..f_h) with 2^(k+F) < 3^h, h <= H (first crossings only),
solves 2^k x + c = sum_j 3^(j-1) 2^(-F_j) * dd (mod 3^h) for x, and marks x mod 3^H.
dd = offset of the world 3x+dd.  No ancestors, no state merging: shares no code with tritdensity.py.
"""

from __future__ import annotations

import argparse
import sys


def marks(H: int, dd: int = 1) -> bytearray:
    M = 3**H
    arr = bytearray(M)
    inv2 = pow(2, -1, M)
    sys.setrecursionlimit(10000)

    def rec(k: int, c: int, h: int, F: int, R: int, inv2F: int) -> None:
        # extend by gap g: R += 3^h * 2^-(F+g) * dd
        for g in range(1, 200):
            F2 = F + g
            h2 = h + 1
            if h2 > H:
                return
            # any crossing possible later? need 2^(k+F2+(H-h2)) < 3^H
            if (1 << (k + F2 + (H - h2))) >= 3**H:
                return
            i2 = inv2F * pow(inv2, g, M) % M
            R2 = (R + pow(3, h, M) * i2 * dd) % M
            if (1 << (k + F2)) < 3**h2:
                mod = 3**h2
                x = (R2 - c) * pow(2, -k, mod) % mod
                arr[x::mod] = b"\x01" * len(range(x, M, mod))
            else:
                rec(k, c, h2, F2, R2, i2)

    k = 0
    while (1 << (k + H)) < 3**H:
        for c in ([0] if k == 0 else range(1, 1 << k, 2)):
            rec(k, c, 0, 0, 0, 1)
        k += 1
    return arr


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--H", type=int, default=8)
    ap.add_argument("--d", type=int, default=1)
    ap.add_argument("--x0", type=int, nargs="+", default=[1])
    a = ap.parse_args()
    H = a.H
    arr = marks(H, a.d)
    M = 3**H
    print(f"H={H} d={a.d} mu(B_<=H) = {sum(arr)}/{M} = {sum(arr) / M:.6f}")
    for x0 in a.x0:
        row = []
        for i in range(0, H):
            mod = 3**i
            a0 = x0 % mod
            sl = arr[a0::mod]
            row.append(f"i={i}:{sum(sl)}/{len(sl)}")
        print(f"x0={x0}:", " ".join(row))


if __name__ == "__main__":
    main()
