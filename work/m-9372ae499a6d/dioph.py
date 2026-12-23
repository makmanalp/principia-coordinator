"""Replay of K*Lambda > 1/4000 for 10^100 <= K <= 10^200 (n-a7c37eea63, from Rossi Part 29).

Lambda = S ln2 - K ln3 > 0.  If K*Lambda < ln2/2 then |S/K - log2 3| < 1/(2K^2), so S/K is a
convergent p/q of log2 3 (Legendre) with S = j p, K = j q.  Minimise j^2 q (p - q*alpha) ln2 over
upper convergents and the least admissible j.  Also replays the note's numeric constants.
"""

from __future__ import annotations

from decimal import Decimal, getcontext
import math

getcontext().prec = 700
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()
ALPHA = LN3 / LN2
LO, HI = 10**100, 10**200


def convergents(x: Decimal, nmax: int = 600) -> list[tuple[int, int]]:
    out = []
    p0, q0, p1, q1 = 1, 0, int(x), 1
    out.append((p1, q1))
    r = x - int(x)
    for _ in range(nmax):
        if r == 0:
            break
        x = 1 / r
        a = int(x)
        r = x - a
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
        out.append((p1, q1))
        if q1 > 10**260:
            break
    return out


def main() -> None:
    best = None
    for p, q in convergents(ALPHA):
        gap = Decimal(p) - q * ALPHA
        if gap <= 0 or q > HI:
            continue
        j = max(1, -(-LO // q))
        if j * q > HI:
            continue
        val = Decimal(j * j * q) * gap * LN2
        if best is None or val < best[0]:
            best = (val, p, q, j)
    assert best is not None
    v, p, q, j = best
    print(
        "min K*Lambda on [1e100,1e200] =",
        f"{float(v):.9e}",
        "at q digits",
        len(str(q)),
        "j",
        j,
    )
    print(
        "x1e9 floor:",
        int(v * 10**9),
        " > 1/4000:",
        v > Decimal(1) / 4000,
        " < ln2/2:",
        v < LN2 / 2,
    )
    # constants of the note
    lg3 = math.log2(3)
    print("15 log2(3)/24 =", 15 * lg3 / 24)
    print("10 log2(3)/24 =", 10 * lg3 / 24)
    print("10800*3^(75/24) =", 8 * 1350 * 3 ** (5 * 15 / 24))
    print("K0 with 400000 < K^0.059: 10^", math.log10(400000) / 0.059)
    print("sqrt2*3^(4/3) =", 2**0.5 * 3 ** (4 / 3))
    for n in range(2, 8):
        print(
            n,
            "log n/n",
            round(math.log2(n) / n, 5),
            "<=",
            round(lg3 / 3, 5),
            "  (2-1/n)log n/n",
            round((2 - 1 / n) * math.log2(n) / n, 5),
            "<=",
            round(5 * lg3 / 9, 5),
        )
    # L bound: m < K/(3 Lambda) < 4000 K^2/3  => L = floor(log2(8m))+1 <= log2(32000/3)+1 + 2 log2 K
    print(
        "L <= ",
        math.log2(32000 / 3) + 1,
        "+ 2 log2 K ; at K=1e200, L+2 <=",
        math.log2(32000 / 3) + 3 + 2 * 200 * math.log2(10),
    )
    print(
        "exponent 5/24 = cg/(c+g) with c=1/3, g=5/9:",
        (1 / 3) * (5 / 9) / (1 / 3 + 5 / 9),
    )


if __name__ == "__main__":
    main()
