"""Finite check of a reading of svenullrich's chat claim (msg 8b394271, 20 Dec):
on 2^t consecutive n starting at N >= 2^t, the number of n with T^(t+1)(2n) != T^(t+1)(2n+1)
equals the number with T^(t+3)(8n+5) != T^(t+3)(8n+6), and both are >= 2^t/(2 sqrt t).
"Miss" is read here as: the two iterates at the clock differ. Stdlib, exact integers.
World d: T(x) = x/2 or (3x+d)/2.  Usage: python3 -I miss_check.py [tmax=16]
"""
import math
import sys


def it(x: int, k: int, d: int) -> int:
    for _ in range(k):
        x = x >> 1 if x % 2 == 0 else (3 * x + d) >> 1
    return x


def row(t: int, start: int, d: int) -> tuple[int, int]:
    a = b = 0
    for n in range(start, start + (1 << t)):
        a += it(2 * n, t + 1, d) != it(2 * n + 1, t + 1, d)
        b += it(8 * n + 5, t + 3, d) != it(8 * n + 6, t + 3, d)
    return a, b


if __name__ == "__main__":
    tmax = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    for d in (1, -1):
        print(f"world 3x{d:+d}:  t | start | miss(2n,2n+1)@t+1 | miss(8n+5,8n+6)@t+3 | 2^t/(2 sqrt t) | share*sqrt t")
        for t in range(4, tmax + 1, 2):
            for start in (1 << t, (1 << t) + 12345, 3 * (1 << t) + 7):
                a, b = row(t, start, d)
                print(f"  {t:2d} | {start:7d} | {a:6d} | {b:6d} | {(1 << t) / (2 * math.sqrt(t)):9.1f} | {a / (1 << t) * math.sqrt(t):.3f}")
