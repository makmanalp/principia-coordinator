#!/usr/bin/env python3
"""Label-level replay of the charging step of Part IV (p. 13) of the paper attached to n-66b66b0cfd:
   "a discrepancy between g(W) and g(3^j W + u) at W = cn+d requires an original discrepancy at n or n'".
Labels with two genuine colours inside 3x+1 (visits5, avoids341; one exceptional edge each).
Counts failed divisions g(Z) != g((Z-u)/3^j), Z = Mn + r, and where they are charged. Stdlib only.
Usage: label_transfer.py LABEL log2LIM N
"""
import sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import labels, transfer_check as tc

name = sys.argv[1]; LIM = 1 << int(sys.argv[2]); N = int(sys.argv[3])
T, g, tab, d = labels.make(name, LIM)
assert d == 1
for (a, b, c, dd) in [(1, 0, 1, 1), (3, 2, 81, 44), (5, 1, 7, 3), (1, 1, 5, 2), (3, 1, 5, 2), (7, 2, 9, 4), (1, 1, 3, 3)]:
    pre, k, e, j, u, M, r, L = tc.check(a, b, c, dd, nmax=5)
    if pre:   # bc = ad: pass to the forms after the common odd step
        v = (b + 1) % 2
        a, b, c, dd = 3 * a, (3 * (a * v + b) + 1) // 2, 3 * c, (3 * (c * v + dd) + 1) // 2
    sh = (2 ** k - 1) * b // a
    failed = at_n = at_n1 = both = uncharged = 0
    for n in range(400, N):          # start above the exceptional edge
        W = c * n + dd
        Z = M * n + r
        assert Z == 3 ** j * W + u and Z > 0
        if g(W) != g(Z):
            failed += 1
            n1 = 2 ** k * n + sh
            x = g(a * n + b) != g(c * n + dd)
            y = g(a * n1 + b) != g(c * n1 + dd)
            at_n += x; at_n1 += y; both += (x and y); uncharged += (not x and not y)
    print("%s  forms (%dn+%d, %dn+%d)%s: k=%d j=%d u=%d M=%d r=%d L=%s | n<%d: failed divisions %d, charged at n %d, at n' %d, both %d, uncharged %d"
          % (name, a, b, c, dd, " [after common odd step]" if pre else "", k, j, u, M, r, L, N, failed, at_n, at_n1, both, uncharged))
