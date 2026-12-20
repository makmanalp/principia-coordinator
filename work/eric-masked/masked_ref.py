"""Stdlib reference for erichou's masked escape sum (msg 9263361737544d21a599d92f941fc51b)."""

import math
import sys


def pmf(n: int, k: int) -> float:
    if k < 0 or k > n or n < 0:
        return 0.0
    return math.comb(n, k) / 2**n


def run(b: int, k: int, r: int) -> tuple[float, float]:
    p = 1 / math.log2(3)
    be = -p * math.log2(p) - (1 - p) * math.log2(1 - p)
    h = math.floor(k ** (1 / (2 * be)))
    t = math.floor(2 * k / (2 - math.log2(3)))
    m = math.ceil(r * math.sqrt(k))
    i0, last, n_tot = t + m, t + 31 * m, t + 33 * m
    q = (n_tot + 2 * m) // 2
    s1 = s2 = 0.0
    cnt = 0
    for n in range(2**k, 2 ** (k + 1)):
        x, y = [8 * n + 5], [8 * n + 6]
        for _ in range(n_tot + 2):
            x.append((3 * x[-1] + b) // 2 if x[-1] & 1 else x[-1] // 2)
            y.append((3 * y[-1] + b) // 2 if y[-1] & 1 else y[-1] // 2)
        jj = [0]
        for v in y:
            jj.append(jj[-1] + (v & 1))
        seen: set[int] = set()
        rep = len(y) + 5
        for s, v in enumerate(y):
            if v in seen:
                rep = s
                break
            seen.add(v)
        for s in range(i0, last - 1, 2):
            if max(x[i0 : s + 1]) > h:
                break
            w = pmf(n_tot - s - 1, q - jj[s])
            if w == 0.0:
                continue
            if y[s] > h:
                s1 += w * (jj[s + 2] - jj[s] - 1)
            elif s < rep:
                s2 += w
        cnt += 1
    return math.sqrt(k) * s1 / cnt, math.sqrt(k) * s2 / cnt


if __name__ == "__main__":
    k, r = int(sys.argv[1]), int(sys.argv[2])
    for b in (1, -1, 5):
        print(b, *(f"{v:.9f}" for v in run(b, k, r)))
