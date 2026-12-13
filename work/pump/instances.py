#!/usr/bin/env python3
"""Known variable-clock theorems as pump instances (exact checks).  python3 -I instances.py"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import T, step, run, word_of, cell, cycle_point, centre
from fractions import Fraction
rnd = random.Random(7)
def it(x, n):
    for _ in range(n): x = T(x)
    return x
# 1. PairPump.centre_two_pump (DreamingOfClouds, landed): prefix 01011, loop 01, exit 0000101100 from (2,-1)
S = run((2, -1), (0, 1, 0, 1, 1)); print('1. centre_two: state after 01011 =', S, ' loop 01 ->', run(S, (0, 1)), ' exit ->', run(S, (0, 0, 0, 0, 1, 0, 1, 1, 0, 0)))
# 2. n-d1cff09db8 (a): pair (y, 9y-1), 3y+14 = 2^N w: prefix = bits of y = 38 mod 128, loop 1, exit 00, clock N+2
p = word_of(38, 7); S = run((2, -1), p)
print('2. node 87/97: prefix', ''.join(map(str, p)), 'state', S, ' loop 1 ->', step(S, 1), ' exit 00 ->', run(S, (0, 0)), ' exit 01 ->', run(S, (0, 1)),
      ' centre y* =', centre(p, (1,)))
# 3. erichou's shell (n-7915b335f0 as audited in n-b29cda1522): pair (x, 9x+2), 11x+32 = 2^N v, helper y = (9x-2208)/256,
#    claimed T^16 x = T^8 y and T^(N+8)(9x+2) = T^N(9y+2) for N = 16+4j (guard 29).
xs = Fraction(-32, 11); us = 9 * xs + 2
def cyc(z):
    seen = []; 
    while z not in seen: seen.append(z); z = z / 2 if z.numerator % 2 == 0 else (3 * z + 1) / 2
    c = seen[seen.index(z):]; return len(c), sum(q.numerator % 2 for q in c), min(c)
print('3. erichou shell: centre x* = -32/11: cycle (period, odds, min) of x*:', cyc(xs), ' of 9x*+2:', cyc(us), '-> direct pair has odd-rate gap, no state loop')
# direct state along x*'s parity sequence: k drifts
st = (2, 2); z = xs; ks = []
for i in range(60):
    st = step(st, z.numerator % 2); z = z / 2 if z.numerator % 2 == 0 else (3 * z + 1) / 2; ks.append(st[0])
print('   direct pair state k along x*: steps 12,24,36,48,60 ->', ks[11], ks[23], ks[35], ks[47], ks[59])
# helper pair (T^8(9x+2), 9y+2): members of the shell found by scanning v (the note's guard on v is not re-derived here)
def members(N, lim=1 << 15):
    out = []
    for v in range(1, lim, 2):
        if (v * 2 ** N - 32) % 11: continue
        x = (v * 2 ** N - 32) // 11
        if (9 * x - 2208) % 256: continue
        y = (9 * x - 2208) // 256
        assert it(x, 16) == it(y, 8)                       # lower contact, fixed clocks
        if it(9 * x + 2, N + 8) == it(9 * y + 2, N) and it(9 * x + 2, N + 7) != it(9 * y + 2, N - 1): out.append((v, x, y))
    return out
def states_of(a, b): return {(k, b - 3 ** k * a if k >= 0 else a - 3 ** (-k) * b) for k in range(-14, 15)}
for N in (16, 20, 24, 28):
    ms = members(N)
    common = None
    for v, x, y in ms:
        s_ = states_of(it(9 * x + 2, 8), 9 * y + 2); common = s_ if common is None else common & s_
    v, x, y = ms[0]; st = sorted(common)[0]; a = it(9 * x + 2, 8); wd = word_of(a, N); tr = [st]
    for bit in wd: tr.append(step(tr[-1], bit))
    S = tr[8]; laps = 0
    while tr[8 + 4 * (laps + 1)] == S and 8 + 4 * (laps + 1) + 8 <= N: laps += 1
    assert all(wd[8 + 4 * l: 12 + 4 * l] == (1, 0, 1, 1) for l in range(laps)) and wd[N - 8:] == (0,) * 8 and tr[N] == (0, 0)
    print('   N=%d: %d members (v = %d mod 2816) with first upper contact at clocks (N+8, N); pair (T^8(9x+2), 9y+2) starts in state %s, prefix %s -> %s, %d laps of 1011, exit 00000000 -> %s'
          % (N, len(ms), ms[0][0] % 2816, st, ''.join(map(str, wd[:8])), S, laps, tr[N]))
print('   => the upper contact of the shell is a pair_pump instance on the helper pair: state (-2,683), prefix 10011011, loop 1011 at (-5,638), exit 0^8, clock 16+4j')
