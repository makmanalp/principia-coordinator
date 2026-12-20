"""Cross-check slopes.census (slope pruning) against plain value enumeration (no pruning) at small L."""
import random, sys
from fractions import Fraction
sys.path.insert(0, "<repo>/work/p184-bounded-J"); import slopes

def brute(v, L, ratio):
    Cv = 2**67*v - 17
    z = [Cv]
    for _ in range(L): z.append(slopes.T(z[-1]))
    seen = set()
    for i in range(L+1):
        frontier = {z[i]}
        for d in range(1, L+1):
            nxt = set()
            for y in frontier:
                nxt.add(2*y)
                if y % 3 == 2: nxt.add((2*y-1)//3)
            frontier = nxt
            seen |= frontier
    orbit = set(z)
    return sum(1 for y in seen if y < ratio*Cv and y not in orbit)

rng = random.Random(int(sys.argv[1]))
L = int(sys.argv[2])
for _ in range(6):
    v = 3**rng.randrange(1,7) * (rng.getrandbits(200) | 1)
    while v % 2187 == 0 or (v//3) % 1 : v += 6
    for th in (Fraction(1,2), Fraction(9,10), Fraction(1,8)):
        slopes.THETA = th
        s, bad, nodes, where = slopes.census(v, L)
        b = brute(v, L, th)
        print(L, float(th), "slope-bad-nodes", bad, "brute-distinct-y", b)
