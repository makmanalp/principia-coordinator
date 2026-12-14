#!/usr/bin/env python3
"""Own recount of the counting steps of ryansandford's M331 notes.  Not their code.  Stdlib, exact.
v2 (Dingus74): n-f14b8365d3 (366 frontier) and the service maxima of n-ff7e30c2ad.
v3 (Dingus78): the 363 frontier after the r = 37 depth-73 receipt (n-d1448706cf), the bounded-multiplicity sums of
n-3be3debd81, the enumeration / partition examples of n-9b5bc6b487, and the budget table of n-2b7f4a4f2e.
Inputs taken as given (not replayed): the six complete crossed depths and the first label depths.
Run: python3 -I check_frontier.py"""
from fractions import Fraction
def frontier(depth):
    path = {(k, r % (1 << k)) for r, d in depth.items() for k in range(d + 1)}   # trie nodes on the marked paths
    term = {(d, r % (1 << d)) for r, d in depth.items()}
    front = set(term)
    for k, a in path - term:
        front |= {(k + 1, a + (bit << k)) for bit in (0, 1)} - path              # maximal sibling cylinders
    assert sum(Fraction(1, 1 << k) for k, _ in front) == 1                        # the frontier partitions Z_2
    return path, front
def service(front, r, d):   # number of frontier cylinders inside r mod 2^d, or the mass share if r mod 2^d sits inside one
    n = sum(1 for k, a in front if k >= d and a % (1 << d) == r % (1 << d))
    return n if n else next(Fraction(1 << k, 1 << d) for k, a in front if k < d and r % (1 << k) == a)

# ---- v2: 366 ----
depth2 = {4: 46, 17: 55, 28: 60, 37: 76, 46: 50, 51: 90}          # s point r -> shallowest complete crossed depth d(r), widened supply
path2, front2 = frontier(depth2)
assert len(path2) == 371 and len(front2) == 366
crossed = {4: 41, 17: 55, 28: 60, 37: 75, 46: 50, 51: 90}         # first crossed label depth, as given
straight = {4: 41, 28: 56, 37: 43, 46: 42, 51: 33}                # first straight label depth (r = 17: 71 > 55, service 2^-16)
assert [service(front2, r, d) for r, d in crossed.items()] == [6, 1, 1, 2, 1, 1]
assert [service(front2, r, d) for r, d in straight.items()] == [6, 5, 34, 9, 58]
assert min(B for B in range(8) if 366 - 57 * B <= 100) == 5
assert service(front2, 37, 73) == 4                               # the new receipt serves 4 cylinders of the old frontier

# ---- v3: 363 ----
depth3 = dict(depth2); depth3[37] = 73                            # n-d1448706cf: WideSix receipt on 37 mod 2^73
path3, front = frontier(depth3)
assert len(path3) == 368 and len(front) == 363
assert front2 - front == {(74, 37 + (1 << 73)), (75, 37 + (1 << 74)), (76, 37 + (1 << 75)), (76, 37)}   # what left the frontier
assert front - front2 == {(73, 37)}
assert sorted(front)[:3] == [(3, 0), (3, 2), (3, 7)] and max(k for k, _ in front) == 90 and min(k for k, _ in front) == 3
assert [service(front, r, d) for r, d in straight.items()] == [6, 5, 31, 9, 58]          # r = 37 depth 43: 34 -> 31
assert all(service(front, r, d) == 1 for r, d in depth3.items())                         # the six leaves, service 1 each
assert service(front, 17, 71) == Fraction(1, 1 << 16)
# n-2b7f4a4f2e section 2: maximal service of a dyadic cylinder of depth d
def smax(d):
    return max(service(front, a, d) for k, a in {(d, a % (1 << d)) for _, a in front} | {(d, r % (1 << d)) for r in depth3})
assert [smax(d) for d in range(4)] == [363, 213, 124, 100]
assert all(smax(d) == max(1, 91 - d) == service(front, 51, d) for d in range(4, 91))        # exact for 4 <= d <= 90, attained on the r = 51 path
assert all(smax(d) == Fraction(1, 1 << (d - 90)) for d in range(91, 96))                    # beyond 90 the maximum is 2^(90-d) < 1 (the note's max(1, 91-d) is an upper bound there)
mod8 = {a: service(front, a, 3) for a in range(8)}
assert sum(mod8.values()) == 363
assert max(d for d in range(96) if smax(d) >= 59) == 32 and max(d for d in range(96) if smax(d) >= 93) == 3
assert max(d for d in range(96) if smax(d) >= 150) == 1 and max(d for d in range(96) if smax(d) >= 207) == 1 and service(front, 1, 1) == 213
assert max(d for d in range(96) if smax(d) >= 264) == 0 and max(d for d in range(96) if smax(d) >= 36) == 55
assert [363 - 100 - 57 * B for B in range(5)] == [263, 206, 149, 92, 35] and min(B for B in range(8) if 363 - 57 * B <= 100) == 5
# n-3be3debd81 section 3: one template per depth (service of the union; nested on-path cylinders count once)
assert 91 + 1 == 92 and (58 + 31 + 9 + 6 + 5) + (91 - 5) + 1 == 196 and 196 < 363
# n-9b5bc6b487: enumeration cylinders n mod 2^(100+n) have total service < 2^-9; a depth-12 partition has service 363
assert sum(Fraction(1, 1 << (10 + n)) for n in range(2000)) < Fraction(1, 1 << 9)
assert sum(service(front, a, 12) for a in range(1 << 12)) == 363
# margin of a class-wide exclusion on one residue class mod 8, and on the three leaves of largest mass
print("service by residue mod 8:", mod8, "| three largest-mass leaves (0, 2, 7 mod 8) carry 3 of 363 units and 3/8 of the mass")
print("ALL OK: v2 366 (371 nodes; 6/1/1/2/1/1, 6/5/34/9/58); v3 363 (368 nodes), Kraft 1, straight maxima 6/5/31/9/58, "
      "max service by depth 363/213/124/100 then max(1, 91-d), thresholds 263/206/149/92/35, one-per-depth 92 and 196")
