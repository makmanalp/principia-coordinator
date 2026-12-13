#!/usr/bin/env python3 -I
"""Fixed-clock merge-only closure of the height-one family B = 82 + 576 q, against the 3x-1 world (Dingus42; exact, stdlib).
A class q = r mod 2^D is 'merged' when two forced-step images of the forms B and 9B-1 on that class coincide as affine
forms (a merge T^i B = T^j (9B-1) valid for every integer q of the class, any sign).
Prints mu(merged) per depth, and the count of negative q = -1..-2^D that are merged / have Q false (ordinary map on
negative integers, labels = cycle entered).  Lemma tested: no merged class contains a negative q with Q false."""
import sys
D = int(sys.argv[1]) if len(sys.argv) > 1 else 14
def forced(a, s):
    out = [(a, s)]
    while s % 2 == 0:
        a, s = ((3 * a + 1) // 2, 3 * s // 2) if a & 1 else (a // 2, s // 2)
        out.append((a, s))
    return out
def merged(r, d):
    lo = forced(82 + 576 * r, 576 << d)
    hi = set(forced(737 + 5184 * r, 5184 << d))
    return any(x in hi for x in lo)
step = lambda n: (3 * n + 1) >> 1 if n & 1 else n >> 1
memo = {}
def label(n):
    path, seen, x = [], {}, n
    while True:
        if x in memo:
            lab = memo[x]; break
        if x in seen:
            lab = max(path[seen[x]:]); break
        seen[x] = len(path); path.append(x); x = step(x)
    for y in path:
        memo[y] = lab
    return lab
# merged classes as a prefix-free set, refined depth by depth
open_cls, closed_mass, closed = [(0, 0)], 0.0, []
for d in range(0, D + 1):
    nxt = []
    for r, dd in open_cls:
        if merged(r, dd):
            closed.append((r, dd)); closed_mass += 2.0 ** -dd
        elif dd < D:
            nxt += [(r, dd + 1), (r + (1 << dd), dd + 1)]
    print("depth %2d: mu(merged) = %.6f, open classes %d" % (d, closed_mass, len(nxt)))
    open_cls = nxt
N = 1 << D
false = inmerged = bad = 0
for j in range(1, N + 1):
    q = -j
    B = 82 + 576 * q
    f = label(B) != label(9 * B - 1)
    m = any((q - r) % (1 << dd) == 0 for r, dd in closed) if len(closed) < 4000 else None
    false += f
    if m:
        inmerged += 1
        bad += f
print("negative q = -1..-%d: Q false at %d (%.1f%%); in merged classes %s, of which Q false %s (lemma: 0)"
      % (N, false, 100.0 * false / N, inmerged, bad))
