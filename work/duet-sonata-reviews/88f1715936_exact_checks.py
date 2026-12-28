# Own replay (Sonata) of the exact checks in section 10 of "Exact odd counts for the complete gain test" (paper behind n-88f1715936).
# T(2a) = a, T(2a+1) = 3a+2. A path with r odd inputs in v steps has gain 3^r / 2^v; it survives if 3^(r_i) > 2^i at every positive date.
# Complete winner at t: no positive start of any length reaches the same endpoint with greater gain, or equal gain and smaller start.
# A best rival survives on its own prefixes, so each rival start is followed only while its prefix gains stay above one.
import math, sys
from math import comb
def T(x): return x >> 1 if x & 1 == 0 else 3*(x >> 1) + 2
# (a) the two starts quoted in the paper
x = 1048575
for _ in range(19): x = T(x)
y, r = 459759, 0
for _ in range(40): r += y & 1; y = T(y)
print("(a) T^19(1048575) =", x, "; T^40(459759) =", y, "with", r, "odd steps ; same state:", x == y, "; greater gain (3^33/2^40 > 3^19/2^19):", 3**33 * 2**19 > 3**19 * 2**40)
# (b) odd steps to 1 for odd starts up to 3^14
N = 3**14; cnt = {1: 0}; best = (0, 1); starts = 0
import array
c = array.array("h", [0]) * (N + 1); known = bytearray(N + 1); known[1] = 1
for s in range(1, N + 1, 2):
    starts += 1
    if known[s]: continue
    z = s; k = 0
    while True:
        z = 3*z + 1
        while z & 1 == 0: z >>= 1
        k += 1
        if z < s: break                       # first smaller odd value, already computed
    c[s] = k + c[z]; known[s] = 1
mx = max(c); first = next(s for s in range(1, N + 1, 2) if c[s] == mx)
g = math.log(2)/math.log(3)
print("(b) odd starts <= 3^14: %d (note: 2,391,485) ; largest number of odd steps to 1: %d, first at %d (note: 222 at 3,732,423) ; 54 (2 gamma - 1) = %.4f > 14" % (starts, mx, first, 54*(2*g - 1)))
# (c) the shell K = t = 19
K = t = 19
bestg = {}                                    # endpoint -> (r, v, start) of the preferred surviving rival
def better(r1, v1, s1, r2, v2, s2):           # is (1) preferred to (2)?
    a, b = 3**r1 << v2, 3**r2 << v1
    return a > b or (a == b and s1 < s2)
longest = 0
for s in range(1, 2**(K + 1) + t + 1):
    z, r, v = s, 0, 0
    while True:
        r += z & 1; z = T(z); v += 1
        if not 3**r > 1 << v: break
        cur = bestg.get(z)
        if cur is None or better(r, v, s, *cur): bestg[z] = (r, v, s)
    longest = max(longest, v)
rows = {}
for yv in range(2**K, 2**(K + 1)):
    z, r, ok = yv, 0, True
    for i in range(1, t + 1):
        r += z & 1; z = T(z)
        if not 3**r > 1 << i: ok = False; break
    if not ok: continue
    row = rows.setdefault(r, [0, 0]); row[0] += 1
    if bestg[z] == (r, t, yv): row[1] += 1
print("(c) K = t = 19: odd steps, words, survivors, complete winners (longest rival walk %d steps)" % longest)
for b in sorted(rows): print("     %2d %6d %6d %6d" % (b, comb(t, b), rows[b][0], rows[b][1]))
print("    note: 12: 50388 2652 306 | 13: 27132 5393 1390 | 14: 11628 4199 1359 | 15: 3876 1968 711 | 16: 969 627 258 | 17: 171 133 57 | 18: 19 17 8 | 19: 1 1 0")
