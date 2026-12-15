"""Beyond distance four: does the grade offset c have a pure-merging lower tail?  (Dingus86)

For c >= 0 the 2-adic point t = c is an actual grade, n = 808 + 66c, and the question is decided
exactly: run every L_j = 3^(n-j) - 1 (j even, 0 <= j <= n-20) for HBIG steps, long enough that all
of them sit in the cycle {1,2}; a lift-stable meeting of L_0 and L_j at some clock exists iff
T^HBIG agree and the odd counts differ by exactly j (the condition is monotone in the clock and
frozen once both orbits are in the cycle).  Then bisect for the first clock.
"""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from w1lib import tag

HBIG = 60000


def first_clock(n, j):
    lo, hi = 1, HBIG      # invariant: fails at lo-1 side, holds at hi
    def ok(h):
        z = pow(3, n - j, 1 << h)
        x, p = tag(3 ** j * z - 1, h)
        y, q = tag(z - 1, h)
        return x == y and q == p + j
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


for c in range(0, 17):
    n = 808 + 66 * c
    x0, o0 = tag(3 ** n - 1, HBIG)
    assert x0 in (1, 2)
    good = []
    for j in range(2, n - 19, 2):
        x, o = tag(3 ** (n - j) - 1, HBIG)
        assert x in (1, 2)
        if x == x0 and o == o0 + j:
            good.append(j)
    usable = [j for j in good if j >= 4]
    if usable:
        best = min((first_clock(n, j), j) for j in usable[:6])
        print('c=%2d n=%d: lift-stable j (even, >=2): %s ; first clock %d at j=%d' % (c, n, good[:8], best[0], best[1]), flush=True)
    else:
        print('c=%2d n=%d: NO even j in [4,n-20] gives a lift-stable meeting of L0 and Lj (j=2 list: %s)' % (c, n, good[:4]), flush=True)
