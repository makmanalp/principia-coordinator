"""Stdlib reference for erichou's central-date parity statistic (msg e7c82bb2)."""

import math
import sys


def stat(b: int, m: int) -> tuple[int, float]:
    big_m = 2**m
    j = math.floor(2 * m / (2 - math.log2(3)))
    num = den = 0.0
    for x in range(big_m // 3 + 1, 3 * big_m):
        w = (1 - abs(math.log(x / big_m, 3))) / x
        if w <= 0:
            continue
        y = x
        for _ in range(j):
            y = (3 * y + b) // 2 if y & 1 else y // 2
        den += w
        if y & 1:
            num += w
    return j, num / den


if __name__ == "__main__":
    for b in (1, -1, 5):
        print(b, *stat(b, int(sys.argv[1])))
