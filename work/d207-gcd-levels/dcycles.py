"""All cycles of the 3x+d map met from odd starts x < B (accelerated odd-to-odd map), exact integers.
Prints, per cycle: K (odd steps), S (halvings), g = gcd(S,K), levels L, and whether the cycle is in the
faithful family F (d | 2^{S/g'} - 3^{K/g'} for some divisor g' > 1 of g, and gcd(x,d) = 1)."""
import sys
from math import gcd

def cycles(d, B):
    seen = {}
    out = []
    for s in range(1, B, 2):
        path = []
        x = s
        while x not in seen:
            seen[x] = s
            path.append(x)
            y = 3 * x + d
            while y % 2 == 0: y //= 2
            x = y
        if seen[x] == s:  # new cycle
            c = path[path.index(x):]
            out.append(c)
    return out

def info(d, c, j=None):
    """Cycle data with the template floor(i S / K) anchored at c[j] (default: the least element)."""
    K = len(c)
    if j is None:
        j = c.index(min(c))
    c = c[j:] + c[:j]
    e = []
    for i in range(K):
        y = 3 * c[i] + d; k = 0
        while y % 2 == 0: y //= 2; k += 1
        assert y == c[(i + 1) % K]
        e.append(k)
    S = sum(e); g = gcd(S, K)
    h = [0]
    for i in range(K - 1):
        h.append(h[-1] + ((i + 1) * S // K - i * S // K) - e[i])
    m = min(h); h = [t - m for t in h]
    F = [gp for gp in range(2, g + 1) if g % gp == 0 and (2**(S // gp) - 3**(K // gp)) % d == 0]
    return K, S, g, max(h) + 1, F, c, e, h

if __name__ == "__main__":
    for d in map(int, sys.argv[2:]):
        for c in cycles(d, int(sys.argv[1])):
            if gcd(c[0], d) != 1: continue
            K, S, g, L, F, c, e, h = info(d, c)
            if g > 1:
                print(f"d={d} K={K} S={S} g={g} L={L} F={F} xmin={c[0]}" + (f" x={c} e={e} h={h}" if K <= 16 else ""))
