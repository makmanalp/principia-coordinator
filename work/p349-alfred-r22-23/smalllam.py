"""Pandoro349: small-Lambda controls for part 23: Knight's evenly spaced word and the one-circuit word, as integer
cycles of 3x + d_w (d_w = Delta / gcd(Delta, N_w)), run through controls.analyse."""
from __future__ import annotations

import sys
from math import gcd

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from controls import analyse  # noqa: E402


def cycle_from_gaps(gaps: list[int]) -> tuple[int, list[int]]:
    K, S = len(gaps), sum(gaps)
    D = 2**S - 3**K
    t, N = 0, 0
    for i, e in enumerate(gaps):
        N += 3 ** (K - 1 - i) * 2**t
        t += e
    g = gcd(N, D)
    d, x = D // g, N // g
    cyc, y = [], x
    while True:
        cyc.append(y)
        y = y // 2 if y % 2 == 0 else (3 * y + d) // 2
        if y == x:
            break
    assert len(cyc) == S
    m = min(v for v in cyc if v % 2)
    i = cyc.index(m)
    return d, cyc[i:] + cyc[:i]


for S, K in [(8, 5), (46, 29), (65, 41), (485, 306)]:
    even = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
    one = [1] * (K - 1) + [S - K + 1]
    for name, w in [("evenly spaced", even), ("one-circuit", one)]:
        d, cyc = cycle_from_gaps(w)
        a = analyse(d, cyc)
        g1, l, _ = a["d1_ratio"]
        print(f"({S},{K}) {name}: d_w = Delta? {d == 2**S - 3**K}  bits(d_w)={d.bit_length()} H={a['H']} B={a['B']} "
              f"J={a['J']} max unmarked={a['maxl']}  log10(3^l/(2^(H+2)Z)) = {float(g1.log10()):.1f}")
