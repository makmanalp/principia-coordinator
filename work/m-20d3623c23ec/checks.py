"""Exact replays for part m-20d3623c23ec (RBlack runs vs the depth clause).

1. control: the run prefilter of runscan.py agrees with brute force over all rows, for a
   large test eps (1/1000, prefilter 9 bits) and e <= 400.
2. 2-adic family: 3^(2^v) mod 2^(v+8), rows 26..v+5, exact black/white at eps = 1/(100*18^5).
4. smallest deep column e = 111979 (rows 79759..79768).
3. near-1 column e = 397573379, L = 630138897: 3^e/2^L by binary exponentiation with
   directed rounding at P bits; rows L-7..L+1 black/white from the enclosure.

Usage: python3 -I checks.py
"""

from __future__ import annotations

import re
from fractions import Fraction

EPSDEN = 100 * 18**5


def is_black(n: int, l: int, epsden: int) -> bool:
    m = 1 << l
    r = n & (m - 1)
    return epsden * min(r, m - r) <= m


def rows_brute(n: int, epsden: int) -> list[int]:
    return [l for l in range(1, n.bit_length() + 1) if is_black(n, l, epsden)]


def rows_prefilter(n: int, epsden: int, k: int) -> list[int]:
    s = bin(n)[2:]
    bl = len(s)
    pat = re.compile("0{%d,}|1{%d,}" % (k, k))
    rows: set[int] = set()
    for mt in pat.finditer(s):
        p1 = bl - 1 - mt.start()
        p0 = bl - 1 - (mt.end() - 1)
        for l in range(max(k + 1, p0 + k), min(bl, p1 + 1) + 1):
            if is_black(n, l, epsden):
                rows.add(l)
    return sorted(rows)


def control() -> None:
    bad = 0
    tot = 0
    for e in range(1, 401):
        n = 3**e
        a = rows_brute(n, 1000)
        b = rows_prefilter(n, 1000, 9)
        tot += len(a)
        bad += a != b
    print(f"[1] control eps=1/1000, e<=400: black cells={tot}, mismatches={bad}")


def two_adic(v: int) -> None:
    e = 2**v
    mod_bits = v + 8
    n = pow(3, e, 1 << mod_bits)  # rows l <= mod_bits only depend on 3^e mod 2^mod_bits
    out = []
    for l in range(26, v + 6):
        out.append(f"{l}:{'B' if is_black(n, l, EPSDEN) else 'w'}")
    print(
        f"[2] e=2^{v}: v2(3^e-1)={((n - 1) & -(n - 1)).bit_length() - 1}; rows "
        + " ".join(out)
    )


def enclose_pow3_over_2L(e: int, L: int, P: int = 400) -> tuple[Fraction, Fraction]:
    """Rigorous lo <= 3^e / 2^L <= hi, via mantissa/exponent pairs truncated to P bits."""

    def norm(m: int, x: int, up: bool) -> tuple[int, int]:
        s = m.bit_length() - P
        if s > 0:
            q = m >> s
            if up and (q << s) != m:
                q += 1
            return q, x + s
        return m, x

    lo = (1, 0)
    hi = (1, 0)
    blo = (3, 0)
    bhi = (3, 0)
    k = e
    while k:
        if k & 1:
            lo = norm(lo[0] * blo[0], lo[1] + blo[1], False)
            hi = norm(hi[0] * bhi[0], hi[1] + bhi[1], True)
        k >>= 1
        if k:
            blo = norm(blo[0] * blo[0], 2 * blo[1], False)
            bhi = norm(bhi[0] * bhi[0], 2 * bhi[1], True)

    def val(p: tuple[int, int]) -> Fraction:
        x = p[1] - L
        return Fraction(p[0] * 2**x) if x >= 0 else Fraction(p[0], 2**-x)

    return val(lo), val(hi)


def near_one() -> None:
    e, L = 397573379, 630138897
    lo, hi = enclose_pow3_over_2L(e, L)
    eps = Fraction(1, EPSDEN)
    print(
        f"[3] 3^e/2^L - 1 in [{float(lo - 1):.9e}, {float(hi - 1):.9e}]  (width {float(hi - lo):.2e})"
    )
    # row L - b has raw = 2^b * x with x = 3^e/2^L in (1/2, 1); th = 2^b x - 2^b while 2^b(1-x) < 1/2
    res = []
    for b in range(-1, 8):
        if b == -1:  # row L+1: raw = x/2 in (1/4, 1/2): th = raw
            black = hi / 2 <= eps
        else:
            d_lo, d_hi = (1 - hi) * 2**b, (1 - lo) * 2**b
            assert d_hi < Fraction(1, 2)
            if d_hi <= eps:
                black = True
            elif d_lo > eps:
                black = False
            else:
                raise SystemExit("undecided")
        res.append(f"L{-b:+d}:{'B' if black else 'w'}")
    print("    rows " + " ".join(res) + f"; eps/delta = {float(eps / (1 - hi)):.4f}")


def smallest() -> None:
    """Smallest deep column found by runscan.py (exhaustive for e <= 132611)."""
    e = 111979
    n = 3**e
    rows = " ".join(
        f"{l}:{'B' if is_black(n, l, EPSDEN) else 'w'}" for l in range(79759, 79769)
    )
    print(f"[4] e={e} (bitlength {n.bit_length()}): rows {rows}")


if __name__ == "__main__":
    control()
    smallest()
    for v in (26, 29, 30, 33):
        two_adic(v)
    near_one()
