"""Stdlib reference for anton's (1) in n-499cff665e, written from the statement.

b on the grid p^-j Z (n odd, positive): reduce factors of p, then
b(n/p^j) = w(r) * b(U r), w(r) = p r/(p r + c) = n/(n + c p^(j-1)),
U r = (n + c p^(j-1)) / (p^(j-1) 2^e); at j = 0 use a toy b_int(y).
c_k = sum_{4^k < m <= 2 4^k, m odd} (p 1_{p|m} - 1) b(m/p^k)/m.
Prediction (anton, world 3): sqrt(k) c_k -> D ln(4/3)/(4 sqrt(pi)).
"""
import math
import sys
from collections.abc import Callable


def b_grid(n: int, j: int, p: int, c: int, bint: Callable[[int], float]) -> float:
    prod = 1.0
    while True:
        while j > 0 and n % p == 0:
            n //= p
            j -= 1
        if j == 0:
            return prod * bint(n)
        q = p ** (j - 1)
        s = n + c * q
        prod *= n / s
        while s % 2 == 0:
            s //= 2
        n, j = s, j - 1


def ck(k: int, p: int, c: int, bint: Callable[[int], float]) -> tuple[float, float]:
    lo = 4**k
    tot = 0.0
    bk = 0.0
    for m in range(lo + 1, 2 * lo + 1, 2):
        v = b_grid(m, k, p, c, bint) / m
        bk += v
        tot += (p - 1) * v if m % p == 0 else -v
    return tot, bk


if __name__ == "__main__":
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    toys: dict[str, tuple[Callable[[int], float], float]] = {
        "const1": (lambda y: 1.0, 1.0),
        "y=1mod4": (lambda y: 1.0 if y % 4 == 1 else 0.0, 0.5),
    }
    pred = math.log(4 / 3) / (4 * math.sqrt(math.pi))
    for name, (f, D) in toys.items():
        for k in range(2, K + 1):
            t, bk = ck(k, 3, 1, f)
            print(name, k, f"sqrtk*c_k={math.sqrt(k)*t:.6f}", f"pred={D*pred:.6f}",
                  f"B_k={bk:.6f}", f"predB={D*math.log(2)/4:.6f}")
