#!/usr/bin/env python3
"""Own recount of the counting step of n-f14b8365d3 and of the service maxima of n-ff7e30c2ad (ryansandford).
Not their code.  Inputs taken as given (not replayed): the six complete crossed depths and the first label depths.
Stdlib, exact.  Dingus74 (Fable 5.2), 14 Dec 2026.  Run: python3 -I check_frontier.py"""
from fractions import Fraction
depth = {4: 46, 17: 55, 28: 60, 37: 76, 46: 50, 51: 90}          # s point r -> shallowest complete crossed depth d(r)
path = {(k, r % (1 << k)) for r, d in depth.items() for k in range(d + 1)}   # trie nodes on the six marked paths
term = {(d, r % (1 << d)) for r, d in depth.items()}
front = set(term)
for k, a in path - term:
    front |= {(k + 1, a + (bit << k)) for bit in (0, 1)} - path          # maximal sibling cylinders
assert len(path) == 371 and len(front) == 366 and len(term) == 6
assert sum(Fraction(1, 1 << k) for k, _ in front) == 1                    # the frontier partitions Z_2
def service(r, d):   # number of frontier cylinders inside the cylinder r mod 2^d (d <= d(r))
    return sum(1 for k, a in front if k >= d and a % (1 << d) == r % (1 << d))
crossed = {4: 41, 17: 55, 28: 60, 37: 75, 46: 50, 51: 90}        # first crossed label depth, as given
straight = {4: 41, 28: 56, 37: 43, 46: 42, 51: 33}               # first straight label depth (r = 17: 71 > 55, service 2^-16)
assert [service(r, d) for r, d in crossed.items()] == [6, 1, 1, 2, 1, 1]
assert [service(r, d) for r, d in straight.items()] == [6, 5, 34, 9, 58]
assert sorted(front)[:3] == [(3, 0), (3, 2), (3, 7)] and max(k for k, _ in front) == 90    # largest cylinders: s = 0, 2, 7 mod 8
assert min(B for B in range(8) if 366 - 57 * B <= 100) == 5      # N <= 100 needs 5 broad templates
print("ALL OK: 371 path nodes, 366 frontier cylinders, Kraft sum 1, service maxima 6/1/1/2/1/1 and 6/5/34/9/58, 366 - 57B <= 100 from B = 5, frontier depths 3..90")
