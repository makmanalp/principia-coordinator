#!/usr/bin/env python3
"""Pair walk on states (k,c), exact integers, stdlib only (Dingus41, backlog #82).
State (k,c), k>=0: y = 3^k x + c.   State (k,c), k<0: x = 3^(-k) y + c.
step(state, bit) with bit = parity of x gives the state of (T x, T y).  T = shortcut map.
Self-test: python3 -I walk.py"""
import random
from fractions import Fraction

def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def step(st, bit):
    k, c = st
    if k >= 0:
        if c % 2 == 0:
            if bit == 0: return (k, c // 2)
            return (k, (3 * c + 1 - 3 ** k) // 2)
        if bit == 0: return (k + 1, (3 * c + 1) // 2)
        if k >= 1: return (k - 1, (c - 3 ** (k - 1)) // 2)
        return (-1, (1 - 3 * c) // 2)
    j = -k
    if c % 2 == 0:
        if bit == 0: return (k, c // 2)
        return (k, (3 * c + 1 - 3 ** j) // 2)
    if bit == 1: return (k - 1, (3 * c + 1) // 2)
    c2 = (c - 3 ** (j - 1)) // 2
    return (0, -c2) if j == 1 else (k + 1, c2)

def run(st, word):
    for b in word: st = step(st, b)
    return st

def holds(st, x, y):
    k, c = st
    return y == 3 ** k * x + c if k >= 0 else x == 3 ** (-k) * y + c

def word_of(x, n):
    w = []
    for _ in range(n): w.append(x & 1); x = T(x)
    return tuple(w)

def cell(word):
    """(r, a, o): the integers with parity word `word` are r + 2^n t, and T^n(r + 2^n t) = a + 3^o t."""
    r, a, o, n = 0, 0, 0, 0
    for b in word:
        if (a - b) % 2:            # shift t by one: r += 2^n, a += 3^o
            r += 1 << n; a += 3 ** o
        if b: a = (3 * a + 1) // 2; o += 1
        else: a //= 2
        n += 1
    return r, a, o

def cycle_point(w):
    """rational fixed point of the affine branch of T^|w| on the cylinder w."""
    r, a, o = cell(w); s = len(w)
    # T^s(x) = a + 3^o (x - r)/2^s  = x  =>  x (2^s - 3^o) = 2^s a - 3^o r
    return Fraction((a << s) - 3 ** o * r, (1 << s) - 3 ** o)

def centre(p, w):
    """rational 2-adic point with parity sequence p w w w ..."""
    xc = cycle_point(w); r, a, o = cell(p); n = len(p)
    # T^n(x) = a + 3^o (x - r)/2^n = xc
    return r + (xc - a) * Fraction(1 << n, 3 ** o)

H1_FORCED = (0, 1, 0, 1, 1, 1)      # B = 18 mod 64 (B = 82 mod 576)
H1_START = (2, -1)

if __name__ == '__main__':
    rnd = random.Random(1)
    bad = 0
    for _ in range(4000):
        k = rnd.randrange(-6, 7); x = rnd.randrange(-10**12, 10**12); y = rnd.randrange(-10**12, 10**12)
        if k >= 0: st = (k, y - 3 ** k * x)
        else: st = (k, x - 3 ** (-k) * y)
        for _ in range(120):
            assert holds(st, x, y)
            st = step(st, x & 1); x = T(x); y = T(y)
        bad += not holds(st, x, y)
    print('step replay: 4000 random pairs x 120 steps, mismatches', bad)
    assert run(H1_START, H1_FORCED) == (2, -28)
    for _ in range(2000):
        n = rnd.randrange(1, 60); x = rnd.randrange(1, 1 << 70); w = word_of(x, n)
        r, a, o = cell(w); t = rnd.randrange(0, 10**9)
        assert x % (1 << n) == r and word_of(r + (t << n), n) == w
        y = r + (t << n)
        for _ in range(n): y = T(y)
        assert y == a + 3 ** o * t
    for w in [(1,), (1, 0), (1, 1, 0), (1, 0, 1, 1), (0, 1, 1, 1, 0)]:
        c = cycle_point(w); z = c
        for b in w:
            assert z.numerator % 2 == b; z = z / 2 if b == 0 else (3 * z + 1) / 2
        assert z == c
    print('cell / cycle_point checks ok; H1 forced prefix -> (2,-28)')
