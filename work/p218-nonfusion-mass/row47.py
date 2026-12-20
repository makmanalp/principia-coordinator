"""CONTROLS row 47 on the mass claim: direct nonfusion counts, written from the statement.

count(D, A, B, k) = #{n in [2^k, 2^(k+1)) : T_D^k(8n+A) != T_D^k(8n+B)},
T_D(x) = x/2 (x even), (3x+D)/2 (x odd). Prints sqrt(k)*count/2^k.
"""

import math
import sys


def count(dd: int, a: int, b: int, k: int) -> int:
    c = 0
    for n in range(2**k, 2 ** (k + 1)):
        x, y = 8 * n + a, 8 * n + b
        for _ in range(k):
            x = x // 2 if x % 2 == 0 else (3 * x + dd) // 2
            y = y // 2 if y % 2 == 0 else (3 * y + dd) // 2
        c += x != y
    return c


for k in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    out = []
    for dd, a, b in ((1, 5, 6), (5, 5, 6), (5, 1, 6), (1, 5, 7)):
        c = count(dd, a, b, k)
        out.append(f"3x+{dd}({a},{b}):{c} m={math.sqrt(k) * c / 2**k:.4f}")
    print(k, " ".join(out), flush=True)
