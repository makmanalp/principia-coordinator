#!/usr/bin/env python3
"""Exact Python model of the wide even-cover Core semantics (Lean Nat: x % 0 = x, x // 0 = 0)."""
K = 196609
LETTERS = {  # symbol: (m, d, M, D, p, q)
    1: (2, 0, 1, 0, 0, 0), 2: (1, 0, 2, 0, 0, 0), 3: (2, 1, 3, 2, 0, 0), 4: (3, 2, 2, 1, 0, 0),
    5: (288, 10, 2592, 89, 288, 10), 6: (2592, 89, 288, 10, 288, 10), 7: (2, 1, 8, 5, 0, 0), 8: (8, 5, 2, 1, 0, 0)}
CH = {'H': 1, 'D': 2, 'O': 3, 'I': 4, 'G': 5, 'R': 6, 'A': 7, 'J': 8}
ZERO = (0, 0, 0, 0, 0, 0)


def nmod(a, m): return a if m == 0 else a % m
def ndiv(a, m): return 0 if m == 0 else a // m


def app(law, a, s):
    m, d, M, D, p, q = law
    if nmod(a, m) == d and nmod(s, m) == 0:
        return (M * ndiv(a, m) + D, M * ndiv(s, m), q + p * ndiv(a, m), p * ndiv(s, m))
    return None


def compose(l, r):
    """Minimal-class law of 'l then r', or None."""
    from math import gcd
    m1, d1, M1, D1 = l[:4]
    m2, d2 = r[:2]
    g = gcd(M1, m2)
    if (d2 - D1) % g:
        return None
    mm = m2 // g
    k0 = ((d2 - D1) // g * pow(M1 // g, -1, mm)) % mm if mm > 1 else 0
    m = m1 * mm
    d = d1 + m1 * k0
    y = app(l, d, m)
    if y is None:
        return None
    z = app(r, y[0], y[1])
    if z is None:
        return None
    return (m, d, z[1], z[0], max(y[3], z[3]), max(y[2], z[2]))


def run_word(laws, syms, a, s):
    A = B = 0
    for x in syms:
        y = app(laws[x], a, s)
        if y is None:
            return None
        a, s, A, B = y[0], y[1], max(A, y[2]), max(B, y[3])
    return a, s, A, B


def leaf_ok(laws, syms, r, h):
    y = run_word(laws, syms, 4 * r + 3, 4 * h)
    if y is None:
        return False
    a, s, A, B = y
    return 0 < a < 4 * r + 3 and s <= 4 * h and A < K * (4 * r + 3) and B <= K * 4 * h
