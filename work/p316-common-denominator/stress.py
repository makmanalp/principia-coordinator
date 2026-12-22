"""Stress test of Prompt 04 at d = 29 and d = 1091 (Pandoro316, own stdlib code, exact integers).

T_d(x) = x/2 (x even), (3x+d)/2 (x odd), on positive units (gcd(x,d)=1). Success g_d(x)=1 iff the orbit
enters the floor [1, FL]: FL = 435 at d=29 (entry into [1,435]); FL = 16365 at d=1091 (every unit of the
floor reaches the cycle of 1, n-fe33a09630, which this script re-checks); d=1 control with FL=1.
Rows: units n in the numerator octave [2^k, 2^(k+1)); pair (n, 3n+2d).
Prints, per k: units, share failing, forward rows F_k (g(n)=1, g(3n+2d)=0), backward rows (0,1),
and checks two exact identities (paper lemma in NOTE.md):
  I1: n = 2 mod 4  =>  g(n) = g(3n+2d)            (no discordant row is 2 mod 4)
  I2: n odd        =>  [n discordant] == [T_d n discordant], same orientation
Also the class statistic of the First test: classes r mod 2^j (j = k - c) of the octave holding >= 1
forward row, against the row share.
Usage: python3 stress.py d kmin kmax [c]
"""

from __future__ import annotations

import sys
from math import gcd


def main() -> None:
    d, kmin, kmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    c = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    FL = {1: 1, 29: 435, 1091: 16365}[d]
    LIM = 3 * (1 << (kmax + 1)) + 2 * d + 8
    lab = bytearray(LIM)  # 0 unknown, 1 success, 2 fail

    def g(x0: int) -> int:
        if x0 < LIM and lab[x0]:
            return lab[x0]
        path: list[int] = []
        seen: set[int] = set()
        x = x0
        while True:
            if x <= FL:
                res = 1
                break
            if x < LIM and lab[x]:
                res = lab[x]
                break
            if x in seen:  # cycle avoiding the floor
                res = 2
                break
            seen.add(x)
            path.append(x)
            x = (3 * x + d) >> 1 if x & 1 else x >> 1
        for y in path:
            if y < LIM:
                lab[y] = res
        return res

    if d > 1:  # re-check: every floor unit returns to the floor (so "enters floor" is absorbing)
        for x in range(1, FL + 1):
            if gcd(x, d) != 1:
                continue
            y = (3 * x + d) >> 1 if x & 1 else x >> 1
            steps = 1
            while y > FL:
                y = (3 * y + d) >> 1 if y & 1 else y >> 1
                steps += 1
                assert steps < 10**6
    print(f"d={d} floor=[1,{FL}]  (k, units, fail share, F_fwd, F_fwd/units, F_bwd/units, I1 viol, I2 viol, "
          f"classes mod 2^(k-{c}) with a fwd row / classes)")
    for k in range(kmin, kmax + 1):
        units = fail = fwd = bwd = i1 = i2 = 0
        occ: set[int] = set()
        mask = (1 << max(k - c, 0)) - 1
        for n in range(1 << k, 1 << (k + 1)):
            if gcd(n, d) != 1:
                continue
            units += 1
            a, b = g(n), g(3 * n + 2 * d)
            if a == 2:
                fail += 1
            if a == 1 and b == 2:
                fwd += 1
                occ.add(n & mask)
            elif a == 2 and b == 1:
                bwd += 1
            if n & 3 == 2 and a != b:
                i1 += 1
            if n & 1:
                t = (3 * n + d) >> 1
                if (a, b) != (g(t), g(3 * t + 2 * d)):
                    i2 += 1
        print(f"{k} {units} {fail / units:.5f} {fwd} {fwd / units:.5f} {bwd / units:.5f} {i1} {i2} "
              f"{len(occ)}/{mask + 1}", flush=True)


if __name__ == "__main__":
    main()
