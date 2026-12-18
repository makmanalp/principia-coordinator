#!/usr/bin/env python3
"""Dingus129: CONTROLS row 1 (world transfer), literal. In 3x+d (d odd) the identities used in the note read
  absorbed (1,2)-class with parity word W (letters of y):  T_d^b(3y+2d) = T_d^b(y)        for every y with word W
  hard cut, word EEO of x:                                  T_d^3(3x+2d) = 9 T_d^3(x) - d
  lower arm next to a peak, classes of (0,2),(0,3):         T_d^b(y+c d) = T_d^b(y)
They are forced-step identities, so they hold in every world; Step itself is conditional on Below there."""
import random
def Td(n, d): return n // 2 if n % 2 == 0 else (3 * n + d) // 2
def Tdn(n, d, j):
    for _ in range(j): n = Td(n, d)
    return n
def word(n, d, b):
    w = []
    for _ in range(b): w.append(n & 1); n = Td(n, d)
    return w
def with_word(W, d):
    r, mod = 0, 1
    for i in range(len(W)):
        if word(r, d, i + 1) != W[:i + 1]: r += mod
        assert word(r, d, i + 1) == W[:i + 1]
        mod *= 2
    return r, mod
def classes(c0, mult, S):   # world 1: y even/any with T^b(mult*y + c0) = T^b(y) on the class
    out = []; stack = [(0, 1), (1, 1)]
    while stack:
        r, b = stack.pop()
        if all(Tdn(mult * y + c0, 1, b) == Tdn(y, 1, b) for y in (r + (1 << b), r + (2 << b), r + (5 << b))):
            out.append((r, b)); continue
        if b == S: continue
        stack.append((r, b + 1)); stack.append((r + (1 << b), b + 1))
    return out
rnd = random.Random(1)
for d in (5, -1, 7, 13, -5):
    bad = n = 0
    for (mult, c0) in ((3, 2), (1, 2), (1, 3)):
        for (r, b) in classes(c0, mult, 12):
            W = word(r + (1 << b), 1, b)
            rd, mod = with_word(W, d)
            for _ in range(3):
                y = rd + mod * rnd.getrandbits(40); n += 1
                if Tdn(mult * y + c0 * d, d, b) != Tdn(y, d, b): bad += 1
    for _ in range(300):
        rd, mod = with_word([0, 0, 1], d); x = rd + mod * rnd.getrandbits(40); n += 1
        if Tdn(3 * x + 2 * d, d, 3) != 9 * Tdn(x, d, 3) - d: bad += 1
    print("world 3x%+d: %d identity instances, failures %d" % (d, n, bad))
