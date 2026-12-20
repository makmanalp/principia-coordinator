"""Stdlib reference for entry.c (Pandoro217): same quantities, small k only.

python3 -I ref.py D A B L k  -> prints rows, nonf, miss_nf, diag, coal, bad_sqrt list
"""

import math
import sys

CS = (5, 10, 15, 20, 30, 40)


def step(v: int, d: int) -> int:
    return (3 * v + d) // 2 if v & 1 else v // 2


def run(d: int, a: int, b: int, lim: int, k: int) -> dict[str, object]:
    d0 = 2 - math.log2(3)
    t_l = 2 * (k + 3 - math.log2(lim)) / d0
    sk = math.sqrt(k)
    cap = 40 * k + 4000
    rows = nonf = miss_nf = diag = coal = 0
    bad = [0] * len(CS)
    for n in range(2**k, 2 ** (k + 1)):
        x, y = 8 * n + a, 8 * n + b
        tx = ty = f = -1
        fused_k = False
        for s in range(cap + 1):
            if f < 0 and x == y:
                f = s
            if s == k:
                fused_k = x == y
            if tx < 0 and x <= lim:
                tx = s
            if ty < 0 and y <= lim:
                ty = s
            if tx >= 0 and ty >= 0 and s >= k:
                break
            x, y = step(x, d), step(y, d)
        rows += 1
        if fused_k:
            continue
        nonf += 1
        if tx < 0 or ty < 0:
            miss_nf += 1
            bad = [v + 1 for v in bad]
            continue
        for i, c in enumerate(CS):
            if abs(tx - t_l) > c * sk or abs(ty - t_l) > c * sk:
                bad[i] += 1
        if 0 <= f <= min(tx, ty):
            coal += 1
        if tx == ty:
            diag += 1
    return {"rows": rows, "nonf": nonf, "miss_nf": miss_nf, "diag": diag, "coal": coal, "bad_sqrt": bad}


if __name__ == "__main__":
    dd, aa, bb, ll, kk = (int(v) for v in sys.argv[1:6])
    print(run(dd, aa, bb, ll, kk))
