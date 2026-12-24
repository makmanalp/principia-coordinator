"""Continued fraction of log_2 3: control of Rhin's (8) on convergents, and a_max below a bound.

Pandoro449, 24 Dec 2026. Run: uv run --with mpmath python -I work/p449-rhin-h0/cf.py [log10_qmax]
"""

from __future__ import annotations

import sys

from mpmath import mp, mpf, log, floor


def main() -> None:
    log10_qmax = int(sys.argv[1]) if len(sys.argv) > 1 else 15
    mp.dps = 2 * log10_qmax + 200
    x = log(mpf(3)) / log(mpf(2))
    l2, l3 = log(mpf(2)), log(mpf(3))
    p0, q0, p1, q1 = 1, 0, int(floor(x)), 1
    y = x - floor(x)
    a_list = [int(floor(x))]
    worst = mpf(0)
    rows = []
    qmax = 10**log10_qmax
    while q1 <= qmax:
        y = 1 / y
        a = int(floor(y))
        y -= a
        a_list.append(a)
        # check Rhin (8) shape at the convergent p1/q1: Lambda = p1 log2 - q1 log3, H = max(p1, q1) = p1
        lam = abs(p1 * l2 - q1 * l3)
        H = max(p1, q1)
        if H >= 2:
            e = -log(lam) / log(mpf(H))
            worst = max(worst, e)
            if log10_qmax <= 15:
                rows.append((q1, p1, float(e), lam >= mpf(H) ** mpf("-7.616")))
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
    # a_max over partial quotients a_{k+1} with q_k <= qmax (the last appended a belongs to the last q_k <= qmax)
    print(
        f"convergents with q <= 10^{log10_qmax}: {len(a_list) - 1}; a_max = {max(a_list[1:])}"
    )
    print(
        f"worst exponent -log|p log2 - q log3| / log H over these: {mp.nstr(worst, 6)} (must be < 7.616)"
    )
    for q, p, e, ok in rows:
        print(f"  q={q} p={p} exponent={e:.4f} Rhin(8) holds: {ok}")


if __name__ == "__main__":
    main()
