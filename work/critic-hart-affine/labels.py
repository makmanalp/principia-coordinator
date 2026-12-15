#!/usr/bin/env python3
"""Labels with a genuine second colour, for testing statements made "under failure" (stdlib only).
  visits5   : 3x+1, g(n)=1 iff the orbit of n visits 5 (one exceptional edge 5 -> 8)        [control 13]
  avoids341 : 3x+1, g(n)=1 iff the orbit of n avoids 341 (one exceptional edge 341 -> 512)   [control 23]
  w-1       : 3x-1, g(n)=1 iff n reaches 1 (other cycles 5, 17)                              [controls 1, 16]
  w5        : 3x+5, g(n)=1 iff n reaches 1 (other cycles 5, 19, 23, 187, 347)                [control 1]
A label object has .T (the world's shortcut map) and .g(n) for any positive n (table below LIM, orbit above).
"""
import sys

def make(name, LIM):
    if name in ("visits5", "avoids341"):
        d = 1
    elif name == "w-1":
        d = -1
    elif name == "w5":
        d = 5
    else:
        raise SystemExit("unknown label " + name)
    def T(x):
        return x >> 1 if not x & 1 else (3 * x + d) >> 1
    tab = bytearray(LIM)
    SMALL = 2048
    # small n: direct simulation with cycle detection
    def direct(n):
        seen = set(); x = n
        hit = set()
        while x not in seen:
            seen.add(x); x = T(x)
        orbit = seen
        if name == "visits5": return 1 if 5 in orbit else 0
        if name == "avoids341": return 0 if 341 in orbit else 1
        return 1 if 1 in orbit else 0
    for n in range(1, min(SMALL, LIM)):
        tab[n] = direct(n)
    for n in range(SMALL, LIM):
        x = n
        while x >= n:
            x = x >> 1 if not x & 1 else (3 * x + d) >> 1
        tab[n] = tab[x]
    def g(n):
        while n >= LIM:
            n = n >> 1 if not n & 1 else (3 * n + d) >> 1
        return tab[n]
    return T, g, tab, d

if __name__ == "__main__":
    name = sys.argv[1]; LIM = 1 << int(sys.argv[2])
    T, g, tab, d = make(name, LIM)
    for j in range(10, int(sys.argv[2]) + 1, 2):
        print(name, "density of ones below 2^%d: %.5f" % (j, sum(tab[1:1 << j]) / ((1 << j) - 1)))
