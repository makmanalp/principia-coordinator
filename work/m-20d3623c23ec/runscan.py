"""Exact scan of vertical RBlack runs (RealPlaceBlocks.RBlack, Lean ledger).

Column exponent e = t + 2j - 2, row l >= 1, raw = 3^e / 2^l, th = signed frac(raw),
eps = 1 / (100 * 18^5).  RBlack: |th| <= eps and raw > 1/2 (i.e. l <= bitlength(3^e)).
With r = 3^e mod 2^l: |th| = min(r, 2^l - r) / 2^l, so black <=> 100*18^5*min(r, 2^l-r) <= 2^l.

Prefilter (exact, not heuristic): |th| <= eps < 2^-27 forces bits l-1 .. l-27 of 3^e to be all
equal, and rows l <= 27 are white (3^e odd gives |th| >= 2^-l).  So only rows inside runs of
>= 27 equal bits are tested, each exactly.

For each column e <= E prints every maximal vertical RBlack run with its top row, length h and
depth h-1 (the depth clause of SlopedProp78Depth at the window's last column needs h-1 <= 3).

Usage: python3 -I runscan.py E [--from E0]
"""

from __future__ import annotations

import re
import sys

EPSDEN = 100 * 18**5
RUN = re.compile(r"0{27,}|1{27,}")


def black(n: int, l: int) -> bool:
    m = 1 << l
    r = n & (m - 1)
    return EPSDEN * min(r, m - r) <= m


def runs_of_column(n: int) -> list[tuple[int, int]]:
    """Maximal vertical RBlack runs (bottom, top) of the column with 3^e = n."""
    s = bin(n)[2:]
    bl = len(s)
    rows: set[int] = set()
    for mt in RUN.finditer(s):
        # string index i <-> bit position bl-1-i
        p1 = bl - 1 - mt.start()
        p0 = bl - 1 - (mt.end() - 1)
        for l in range(max(28, p0 + 27), min(bl, p1 + 1) + 1):
            if black(n, l):
                rows.add(l)
    out: list[tuple[int, int]] = []
    for l in sorted(rows):
        if out and out[-1][1] == l - 1:
            out[-1] = (out[-1][0], l)
        else:
            out.append((l, l))
    return out


def main() -> None:
    E = int(sys.argv[1])
    e0 = int(sys.argv[sys.argv.index("--from") + 1]) if "--from" in sys.argv else 1
    n = pow(3, e0)
    nblack = 0
    deep = 0
    for e in range(e0, E + 1):
        for b, t in runs_of_column(n):
            h = t - b + 1
            nblack += h
            flag = "DEEP" if h - 1 >= 4 else ""
            deep += flag == "DEEP"
            print(f"e={e} run rows {b}..{t} h={h} depth={h - 1} {flag}", flush=True)
        n *= 3
    print(f"done e={e0}..{E}: black cells={nblack}, runs with depth>=4: {deep}")


if __name__ == "__main__":
    main()
