"""Controls for the Rhin (8) reconstruction (Pandoro449, 24 Dec 2026).

Run: uv run --with mpmath python -I work/p449-rhin-h0/controls.py
Exact integer/rational checks for small n, written from the statement of the construction
(H_n(x) = 12^7 prod Q_i(x)^[b_i n], integrals over [2,3] and [3,4]); no outside code used.
"""

from __future__ import annotations

from fractions import Fraction
from math import lcm

from mpmath import mp, mpf, log, quad

mp.dps = 120
BSTR = ("0.704324", "0.552418", "0.447582", "0.109072", "0.038934", "0.054368")
QPOLY: list[list[int]] = [
    [-3, 1],
    [-2, 1],
    [-4, 1],
    [-12, 5],
    [144, -102, 17],
    [144, -108, 19],
]  # low to high


def pmul(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def ppow(a: list[int], e: int) -> list[int]:
    r = [1]
    for _ in range(e):
        r = pmul(r, a)
    return r


def Hn(
    n: int,
    bs: tuple[str, ...] = BSTR,
    polys: list[list[int]] = QPOLY,
    pref: int = 12**7,
) -> list[int]:
    h = [pref]
    for bstr, q in zip(bs, polys):
        e = (Fraction(bstr) * n).__floor__()
        h = pmul(h, ppow(q, e))
    return h


def forms(n: int, h: list[int]) -> tuple[int, Fraction, Fraction, bool]:
    """c_n and the rational parts r1, r2 of J_1 = int_2^3 H x^{-n-1}, J_2 = int_3^4 H x^{-n-1};
    J_i = c_n theta_i + r_i, theta_1 = log(3/2), theta_2 = log(4/3). Also: is d_n r_i integral?"""
    cn = h[n] if n < len(h) else 0
    r1 = Fraction(0)
    r2 = Fraction(0)
    for j, cj in enumerate(h):
        if j == n or cj == 0:
            continue
        k = j - n
        r1 += Fraction(cj, k) * (Fraction(3) ** k - Fraction(2) ** k)
        r2 += Fraction(cj, k) * (Fraction(4) ** k - Fraction(3) ** k)
    dn = lcm(*range(1, n + 1))
    ok = (dn * r1).denominator == 1 and (dn * r2).denominator == 1
    return cn, r1, r2, ok


def ideal_ok(n: int, h: list[int]) -> bool:
    return all(h[j] % 12 ** (n - j) == 0 for j in range(min(n, len(h))))


def main() -> None:
    a_ref = mpf("-1.509759796830876678951848366488827722031")
    b_ref = mpf("2.882295812973854796373142995559288167463")
    t1, t2 = log(mpf(3) / 2), log(mpf(4) / 3)
    print(
        "n  deg<=2n ideal d_n*r integral alt.signs | (1/n)log|J1| (1/n)log|J2| (1/n)log|c_n|  quad-check"
    )
    for n in [10, 20, 30, 40, 60, 80, 100, 150, 200, 260]:
        mp.dps = 3 * n + 60
        t1, t2 = log(mpf(3) / 2), log(mpf(4) / 3)
        h = Hn(n)
        deg = len(h) - 1
        alt = all(
            h[j] != 0 and (h[j] > 0) == ((deg - j) % 2 == 0) for j in range(deg + 1)
        )
        cn, r1, r2, ok = forms(n, h)
        J1 = cn * t1 + mpf(r1.numerator) / r1.denominator
        J2 = cn * t2 + mpf(r2.numerator) / r2.denominator
        qc = ""
        if n <= 40:
            f = lambda x, h=h, n=n: sum(c * x ** (j - n - 1) for j, c in enumerate(h))  # noqa: E731
            q1 = quad(f, [2, mpf(9) / 4, 3])
            q2 = quad(f, [3, mpf(7) / 2, 4])
            qc = f"{mp.nstr(abs(q1 / J1 - 1), 3)} {mp.nstr(abs(q2 / J2 - 1), 3)}"
        print(
            n,
            deg <= 2 * n,
            ideal_ok(n, h),
            ok,
            alt,
            "|",
            mp.nstr(log(abs(J1)) / n, 8),
            mp.nstr(log(abs(J2)) / n, 8),
            mp.nstr(log(abs(cn)) / n, 8),
            qc,
        )
    print(
        f"limits: a = {mp.nstr(a_ref, 10)}, b = {mp.nstr(b_ref, 10)} (slow 1/n convergence from 12^7, floors, poly factors)"
    )

    # consecutive-determinant data: det(w_n, w_{n+1}, w_{n+2}), w = (q, p1, p2); the proof does not need it
    print(
        "\nconsecutive 3x3 determinants (sign only; zero would break the classical route, not ours):"
    )
    zeros = []
    for n in range(12, 61):
        rows = []
        for m in (n, n + 1, n + 2):
            h = Hn(m)
            cn, r1, r2, _ = forms(m, h)
            dn = lcm(*range(1, m + 1))
            rows.append((dn * cn, int(dn * r1), int(dn * r2)))
        (a1, b1, c1), (a2, b2, c2), (a3, b3, c3) = rows
        det = (
            a1 * (b2 * c3 - b3 * c2)
            - b1 * (a2 * c3 - a3 * c2)
            + c1 * (a2 * b3 - a3 * b2)
        )
        if det == 0:
            zeros.append(n)
    print(f"n in [12,60]: zero determinants at {zeros if zeros else 'none'}")

    # negative controls
    print("\nnegative controls:")
    for pref in (12**7, 12**5, 12**4, 1):
        bad = [n for n in range(1, 120) if not ideal_ok(n, Hn(n, pref=pref))]
        print(
            f"  prefactor 12^{ {12**7: 7, 12**5: 5, 12**4: 4, 1: 0}[pref] }: ideal condition fails at n = {bad[:6]}{'...' if len(bad) > 6 else ''}"
        )
    mut = [q[:] for q in QPOLY]
    mut[4] = [145, -102, 17]
    bad = [n for n in range(1, 120) if not ideal_ok(n, Hn(n, polys=mut))]
    print(f"  Q5 constant 144 -> 145: ideal condition fails at n = {bad[:6]}")
    h = Hn(55, polys=mut)
    print(f"  ... and d_n * rational parts integral at n=55: {forms(55, h)[3]}")


if __name__ == "__main__":
    main()


def integrality_breaks() -> None:
    """Deliberately broken input that the d_n-integrality check must reject (witness printed)."""
    for pref in (1, 12):
        for n in range(8, 80):
            h = Hn(n, pref=pref)
            if not forms(n, h)[3]:
                cn, r1, r2, _ = forms(n, h)
                dn = lcm(*range(1, n + 1))
                print(
                    f"  prefactor {pref}: d_n*r not integral at n={n}; denominators {(dn * r1).denominator}, {(dn * r2).denominator}"
                )
                break
        else:
            print(f"  prefactor {pref}: integral for all n < 80")


if __name__ == "__main__":
    integrality_breaks()
