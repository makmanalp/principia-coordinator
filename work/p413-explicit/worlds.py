"""CONTROLS row 1/2: the unit-increment identity g_i g_{i+1} | x_i - x_{i+r} (used in section 5)
on real cycles of 3x-1 (transfers: alphabet {-1,0,1}) and 3x+5 (correction 5, outside the alphabet)."""
from math import gcd


def odd_cycle(x: int, d: int) -> list[int]:
    seen, out = set(), []
    while x not in seen:
        seen.add(x); out.append(x)
        y = 3 * x + d
        while y % 2 == 0:
            y //= 2
        x = y
    return out[out.index(x):]


for d, x0 in ((-1, 5), (-1, 17), (5, 19), (5, 23), (5, 187), (5, 347)):
    cyc = odd_cycle(x0, d)
    K = len(cyc)
    viol = 0; tot = 0; ex = None
    for r in range(1, K):
        for i in range(K):
            a, b = cyc[i], cyc[(i + r) % K]
            a1, b1 = cyc[(i + 1) % K], cyc[(i + r + 1) % K]
            tot += 1
            if (a - b) % (gcd(a, b) * gcd(a1, b1)):
                viol += 1; ex = ex or (r, i, a, b, a1, b1)
    print(f"3x{d:+d} cycle from {x0}: K={K} pairs={tot} identity violations={viol} example={ex}")
