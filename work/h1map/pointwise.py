#!/usr/bin/env python3
"""Pointwise checks (stdlib, exact integers, no helpers).
(a) share of each partition row inside the landed chart class 280260370 mod 18345885696;
(b) on the marked line B(s) = 1923211028885266 + 3043362286338048 s and on its owner line
    O(s) = 23186861362 + 36691771392 s: for s < S, do the two arms x, 9x-1 meet at the same clock
    (OriginalPaidRayResidual.Merged)? Both orbits reach 1 here, so this is stopping-time parity.
(c) the X = -1 branch of ray 29 lies in the Lean-paid Pivots class.
Usage: python3 -I pointwise.py [S]"""
import sys
RHO = 10224495779
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def steps(x):
    n = 0
    while x != 1: x = T(x); n += 1
    return n
def merged(x):
    # with both orbits ending in the cycle 1 -> 2 -> 1, T^t x = T^t (9x-1) for some t iff equal parity
    return (steps(x) - steps(9*x - 1)) % 2 == 0
if __name__ == '__main__':
    S = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
    M = 18345885696; R = 280260370
    assert M == 2**23 * 3**7 and (82 + 576*RHO) % M == R
    # B = 82+576u in the chart class iff u = RHO mod 2^17 3^5
    print('chart class <=> u = RHO mod 2^17*3^5; rows met: (2,k) for k >= 18 on u = RHO mod 243 (1/243 of the row);',
          '(3,m,e) for m >= 6 entirely; none for m <= 5 or k <= 17')
    for k in range(1, 25):
        u = RHO + 2**(k-1)
        inside = (u - RHO) % 2**17 == 0
        assert inside == (k >= 18)
    for m in range(1, 8):
        for e in (1, 2):
            u = RHO + e*2**24*3**(m-1)
            assert ((u - RHO) % (2**17*3**5) == 0) == (m >= 6)
    assert 165393231634 % M == R          # gate 16 of b6561_3297 lies in the chart class
    for name, a, s in (('marked buyer line', 1923211028885266, 3043362286338048),
                       ('owner line', 23186861362, 36691771392)):
        mer = [t for t in range(S) if merged(a + s*t)]
        ms = set(mer); non = [t for t in range(S) if t not in ms][:8]
        print('%s: %d of first %d points Merged; first non-Merged s: %s' % (name, len(mer), S, non))
    both = sum(1 for t in range(S) if not merged(1923211028885266 + 3043362286338048*t)
               and not merged(23186861362 + 36691771392*t))
    print('points s < %d with neither buyer nor owner Merged: %d' % (S, both))
    t = 215067764673702541966
    print('ray 29 X=-1 class mod 2^24:', t % 2**24, '(Pivots class 5782158)')
    a, s, oa, os_ = 1923211028885266, 3043362286338048, 23186861362, 36691771392
    first = [t for t in range(200) if not merged(a + s*t) and not merged(oa + os_*t)][:6]
    print('first s with neither Merged:', first)
    for t in first[:3]:
        B = a + s*t; O = oa + os_*t
        print('  s=%d B=%d O=%d clocks to 1: B %d, 9B-1 %d, O %d, 9O-1 %d' % (t, B, O, steps(B), steps(9*B-1), steps(O), steps(9*O-1)))
