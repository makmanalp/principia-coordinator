"""Small exact factoring helpers (trial division + Miller-Rabin + Pollard rho, stdlib)."""
from __future__ import annotations

import math
import random


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):  # deterministic below 3.3e24
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n: int, rng: random.Random) -> int:
    while True:
        c = rng.randrange(1, n)
        y = x = rng.randrange(n)
        g = 1
        while g == 1:
            q = 1
            for _ in range(256):
                x = (x * x + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                q = q * (x - y) % n
            g = math.gcd(q, n)
        if g != n:
            return g


def factor(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    rng = random.Random(1)
    p = 2
    while p < 10000 and p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if is_prime(m):
            out[m] = out.get(m, 0) + 1
        else:
            g = rho(m, rng)
            stack += [g, m // g]
    return dict(sorted(out.items()))


def divisors(fac: dict[int, int]) -> list[int]:
    ds = [1]
    for p, e in fac.items():
        ds = [d * p**k for d in ds for k in range(e + 1)]
    return sorted(ds)
