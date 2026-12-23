#!/usr/bin/env python3
"""Independent finite checks of two Plasma AI statements (written from the statements; stdlib only).

(R) Residue lemma (iii) [their Prop. 'The residue lemma, T1', part (iii)]:
    x uniform on D >= max(3, 2^t) consecutive positive integers, Z_t(x) = (T^t x, J_t(x)).
    Claim: || L(Z_t | x = a mod 3) - L(Z_t) ||_1 = O_B(t^-B) for every class a.
    Here: D = 3 * 2^t * K (each class has exactly 2^t K members), several first points, exact L1.

(A) One-step averaging [their Lemma 10.6], in the dated form needed for arrival-time observables:
    m_w(s) = Pr_{x uniform on [1, 2^w]} [ t_1(x) = s ]   (t_1 = first time the T-orbit is at 1)
    R_w = sum_s | 2 m_w(s) - m_{w-1}(s-1) - m_{w+theta-1}(s-1) |,   theta = log2(3).
    Claim (their lemma, with the date carried along): R_w << w^-A for every A.
    Also the date-free version for the mark G = [orbit passes through 5].
Negative control: the same residual with the WRONG up-step theta' = 1.5 (must not be small).
"""
from __future__ import annotations

import math
from collections import Counter

THETA = math.log2(3)


def state(x: int, t: int) -> tuple[int, int]:
    j = 0
    for _ in range(t):
        if x & 1:
            x = (3 * x + 1) >> 1
            j += 1
        else:
            x >>= 1
    return x, j


def residue_check() -> None:
    print("(R) residue lemma (iii): L1 distance between L(Z_t | x = a mod 3) and L(Z_t)")
    for t in range(2, 17):
        k = 4 if t <= 12 else 1
        d = 3 * (1 << t) * k
        row = []
        for first in (1, 10**6 + 7, 3**30 + 1):
            tot: Counter = Counter()
            cls = [Counter(), Counter(), Counter()]
            for x in range(first, first + d):
                z = state(x, t)
                tot[z] += 1
                cls[x % 3][z] += 1
            worst = 0.0
            for a in range(3):
                dist = sum(abs(3 * cls[a].get(z, 0) - c) for z, c in tot.items()) / d
                worst = max(worst, dist)
            row.append(worst)
        print(f"  t={t:2d} D={d:8d}  max_a L1: first=1: {row[0]:.4f}  first=10^6+7: {row[1]:.4f}  first=3^30+1: {row[2]:.4f}")


def averaging_check(wmax: int = 22) -> None:
    lim = int(2 ** (wmax + THETA - 1)) + 2
    t1 = [0] * (lim + 1)          # arrival time at 1 (shortcut steps)
    p5 = bytearray(lim + 1)       # passes through 5
    t1[1] = 0
    for x0 in range(2, lim + 1):
        x, n = x0, 0
        hit5 = x0 == 5
        while x >= x0 and x != 1:
            x = (3 * x + 1) >> 1 if x & 1 else x >> 1
            n += 1
            if x == 5:
                hit5 = True
        # now x < x0 (memoised)
        t1[x0] = n + t1[x]
        p5[x0] = 1 if (hit5 or p5[x]) else 0
    p5[5] = 1

    def law_dates(top: float) -> Counter:
        n = int(2 ** top)
        c: Counter = Counter()
        for x in range(1, n + 1):
            c[t1[x]] += 1
        return Counter({s: v / n for s, v in c.items()})

    def mean5(top: float) -> float:
        n = int(2 ** top)
        return sum(p5[1 : n + 1]) / n

    print("\n(A) one-step averaging residuals (dated observable 1[t_1 = s]; date-free mark 'passes through 5')")
    print("     w   R_w(dates)  R_w(dates, wrong step 1.5)   |2 m_w - m_{w-1} - m_{w+theta-1}| for f_5")
    cache: dict[float, Counter] = {}

    def L(top: float) -> Counter:
        key = round(top, 9)
        if key not in cache:
            cache[key] = law_dates(top)
        return cache[key]

    for w in range(6, wmax + 1):
        a, lo, up = L(w), L(w - 1), L(w + THETA - 1)
        wrong = L(w + 1.5 - 1) if w + 0.5 <= wmax + THETA - 1 else None
        keys = set(a) | {s + 1 for s in lo} | {s + 1 for s in up}
        r = sum(abs(2 * a.get(s, 0) - lo.get(s - 1, 0) - up.get(s - 1, 0)) for s in keys)
        rw = (sum(abs(2 * a.get(s, 0) - lo.get(s - 1, 0) - wrong.get(s - 1, 0)) for s in keys | {s + 1 for s in wrong})
              if wrong else float("nan"))
        r5 = abs(2 * mean5(w) - mean5(w - 1) - mean5(w + THETA - 1))
        print(f"    {w:2d}   {r:.5f}     {rw:.5f}                    {r5:.6f}")


if __name__ == "__main__":
    residue_check()
    averaging_check()
