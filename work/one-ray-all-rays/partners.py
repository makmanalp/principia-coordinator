#!/usr/bin/env python3
"""Independent replay of the external-partner partition of n-a34dd29bd8 (figodumbo).
Stdlib only, exact integers.  Usage: python3 -I partners.py [maxj] > partners.txt

For u = r + 3^d t, B = 82 + 576 u.  T = shortcut map.  T^6(B) = 107+729u, T^6(9B-1) = 935+6561u.
Search backwards for C(t) = a + 2^j 3^i t  with  T^j(C) = one arm, T^j(9C-1) = the other arm
(straight: C under B; swapped: C under 9B-1), C>0, C = 1 mod 9, C != 82 mod 576 for every t.
Each accepted witness is re-verified forwards as an affine identity in t.
Output line: r d order j a i   (C = a + 2^j*3^i*t, class u = r mod 3^d, order S or X)
"""
import sys
from fractions import Fraction as Fr
from math import gcd
MAXJ = int(sys.argv[1]) if len(sys.argv) > 1 else 50

def T_aff(a, s, steps):
    """iterate shortcut on the affine form a+s*t; returns None if parity is not forced"""
    for _ in range(steps):
        if s % 2: return None
        if a % 2: a, s = (3*a+1)//2, 3*s//2
        else: a, s = a//2, s//2
    return a, s

def verify(r, d, order, j, a, i):
    s = 2**j * 3**i
    lo = (107+729*r, 3**(6+d)); up = (935+6561*r, 3**(8+d))
    x = T_aff(a, s, j); y = T_aff(9*a-1, 9*s, j)
    assert x is not None and y is not None
    if order == 'S': assert x == lo and y == up, (r, d, j, a, i)
    else: assert x == up and y == lo, (r, d, j, a, i)
    assert a > 0 and a % 9 == 1 and s % 9 == 0
    assert (a-82) % gcd(s, 576) != 0          # C != 82 mod 576 for all t
    return True

def filt(a, i, b, k):
    D = Fr(a, 3**i) - Fr(b, 3**k)
    lo = -(Fr(3, 2)**(k-4) - 1) / 3**k
    hi = (Fr(3, 2)**(i-2) - 1) / 3**i + Fr(1, 81 * 2**(i-2))
    return lo <= D <= hi

def inv(a, i):
    out = [(2*a, i)]
    if a % 3 == 2 and i >= 1: out.append(((2*a-1)//3, i-1))
    return out

def search(r, d):
    lo = (107+729*r, 6+d); up = (935+6561*r, 8+d)
    front = {'S': {(lo[0], lo[1], up[0], up[1])}, 'X': {(up[0], up[1], lo[0], lo[1])}}
    for j in range(0, MAXJ+1):
        for order in ('S', 'X'):
            best = None
            for (a, i, b, k) in front[order]:
                if k == i+2 and b == 9*a-1 and a > 0 and a % 9 == 1 and (a-82) % gcd(2**j*3**i, 576) != 0:
                    if best is None or a < best[0]: best = (a, i)
            if best: return (order, j, best[0], best[1])
        for order in ('S', 'X'):
            nxt = set()
            for (a, i, b, k) in front[order]:
                if not filt(a, i, b, k): continue
                for (a2, i2) in inv(a, i):
                    if i2 < 2 or a2 % 3 == 0: continue
                    for (b2, k2) in inv(b, k):
                        if k2 < 4 or b2 % 3 == 0: continue
                        nxt.add((a2, i2, b2, k2))
            front[order] = nxt
        if not front['S'] and not front['X']: return None
    return None

def main():
    todo = [(0, 0)]; found = []; remaining = {}
    while todo:
        r, d = todo.pop(0)
        w = search(r, d)
        if w:
            verify(r, d, *w); found.append((r, d) + w)
            print(r, d, *w, flush=True)
        else:
            remaining[d] = remaining.get(d, 0) + 1
            for s in range(3): todo.append((r + s*3**d, d+1))
    from collections import Counter
    print('#classes', len(found), 'straight', sum(1 for f in found if f[2]=='S'),
          'swapped', sum(1 for f in found if f[2]=='X'))
    print('#by depth', sorted(Counter(f[1] for f in found).items()))
    print('#misses by depth', sorted(remaining.items()))
    print('#max j', max(f[3] for f in found))
    assert sum(Fr(1, 3**f[1]) for f in found) == 1
    print('#mass 1 exactly')
main()
