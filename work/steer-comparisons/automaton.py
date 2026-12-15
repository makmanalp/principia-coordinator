"""The pair-type automaton (stdlib, exact).  State (k, e), k >= 0: the pair (y, 3^k*y + e), y a free variable.
One shortcut step on both members, by the parity of y (each half of the y's):
  y even, e even -> (k, e/2)              y even, e odd -> (k+1, (3e+1)/2)
  y odd,  e even -> (k, (3e+1-3^k)/2)     y odd,  e odd -> (k-1, (e-3^(k-1))/2)   [k = 0: (1, (1-3e)/2)]
(0, 0) = merged (free).  Start (0, 1) = consecutive integers.  Run: python3 -I automaton.py [K]"""
import sys
from fractions import Fraction

def step(k, e):
    if (k, e) == (0, 0):
        return [(0, 0), (0, 0)]
    if e % 2 == 0:
        ev, od = (k, e // 2), (k, (3 * e + 1 - 3 ** k) // 2)
    else:
        ev = (k + 1, (3 * e + 1) // 2)
        od = (k - 1, (e - 3 ** (k - 1)) // 2) if k >= 1 else (1, (1 - 3 * e) // 2)
    return [canon(*ev), canon(*od)]

def canon(k, e):
    return (0, abs(e)) if k == 0 else (k, e)

def check_step(samples=200):
    """Exact-integer check of the transition rules on real pairs."""
    import random
    rnd = random.Random(1)
    T = lambda x: x // 2 if x % 2 == 0 else (3 * x + 1) // 2
    for _ in range(samples):
        k, e, y = rnd.randrange(0, 5), rnd.randrange(-40, 41), rnd.randrange(100, 10 ** 6)
        z = 3 ** k * y + e
        y2, z2 = T(y), T(z)
        k2, e2 = step(k, e)[y % 2]
        ok = (z2 == 3 ** k2 * y2 + e2) or (y2 == 3 ** k2 * z2 + e2) or (k2 == 0 and abs(z2 - y2) == e2)
        assert ok, (k, e, y)
    return samples

def evolve(K, start=(0, 1)):
    dist = {start: Fraction(1)}
    rows = []
    for t in range(1, K + 1):
        new = {}
        for (st, w) in dist.items():
            for s2 in step(*st):
                new[s2] = new.get(s2, 0) + w / 2
        dist = new
        rows.append((t, float(1 - dist.get((0, 0), 0)), len(dist)))
    return rows, dist

def reachable(depth, start=(0, 1)):
    seen, frontier = {start: 0}, [start]
    for t in range(1, depth + 1):
        nxt = []
        for st in frontier:
            for s2 in step(*st):
                if s2 not in seen:
                    seen[s2] = t; nxt.append(s2)
        frontier = nxt
    return seen

if __name__ == '__main__':
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 28
    print('transition rules checked on', check_step(), 'random integer pairs')
    rows, dist = evolve(K)
    print('depth  unmerged_measure  sqrt(depth)*unmerged  states')
    for t, u, n in rows:
        if t % 2 == 0: print('%5d  %.6f  %.4f  %d' % (t, u, u * t ** 0.5, n))
    seen = reachable(min(K, 22))
    for k in range(0, 4):
        es = sorted(e for (kk, e) in seen if kk == k and abs(e) <= 12)
        print('reachable from (0,1), k=%d, |e|<=12:' % k, es)
    miss = [(k, e) for k in range(0, 3) for e in range(-12, 13) if canon(k, e) not in seen and (k, e) != (0, 0)]
    print('not reached within depth %d (|e|<=12, k<=2):' % min(K, 22), miss)
