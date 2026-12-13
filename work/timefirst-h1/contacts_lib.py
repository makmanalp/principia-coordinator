"""Shared helpers (exact integers)."""

import json, sys
def T(n): return n >> 1 if n % 2 == 0 else (3 * n + 1) >> 1
def end(c0, c1, j):
    o = 0; x = c0
    for _ in range(j):
        if x & 1: o += 1
        x = T(x)
    return x, c1 * 3**o >> j, o
def v(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
