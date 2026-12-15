"""Cycles of the shortcut map for 3x+d (odd points < LIM): min, odd period K, shortcut period P, ratio."""
import sys
from math import log2
def step(x, d): return x >> 1 if x % 2 == 0 else (3 * x + d) >> 1
def cycles(d, LIM=20000):
    seen = {}
    out = []
    for x0 in range(1, LIM, 2):
        x = x0; path = []
        for _ in range(100000):
            if x in seen: break
            seen[x] = None; path.append(x)
            x = step(x, d)
            if x > 10**12: break
        if x in path:
            i = path.index(x); cyc = path[i:]
            odd = sorted(v for v in cyc if v % 2)
            out.append((min(cyc), len(odd), len(cyc), odd))
    return out
if __name__ == "__main__":
    for d in map(int, sys.argv[1:]):
        for mn, K, P, odd in cycles(d):
            print(f"d={d} min={mn} K={K} P={P} ratio={P/K:.5f} log2(3+d/min)={log2(3+d/mn):.4f} odd={odd if K<8 else odd[:6]+['...']}")
