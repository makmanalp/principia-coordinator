#!/usr/bin/env python3
"""Independent replay of the paid / fork / merged leaves of out/*.tsv by integer iteration of T (no engine import).
For each identity T^i(f(z)) = T^j(g(z)) claimed for all z >= 0: 2^i | slope(f), 2^j | slope(g) (so the parity word
of each side is the same for every z) and equality at z = 0 and z = 1 (two points fix an affine identity); also
checked at z = 2, 5, 11.  Helper conditions: Bottom, 0 < c0 < A, c1 <= S, hence 0 < c(z) < B(z) and face price.
Usage: python3 -I replay.py out/*.tsv"""
import sys, re
def T(n): return n//2 if n % 2 == 0 else (3*n + 1)//2
def v2(n): return (n & -n).bit_length() - 1
def it(n, j):
    for _ in range(j): n = T(n)
    return n
def val(f, z): return f[0] + f[1]*z
def end(f):                       # fully forced endpoint of a form: (clock, sample values)
    j = v2(f[1]); return j, tuple(it(val(f, z), j) for z in (0, 1, 2, 5, 11))
def up(f): return (9*f[0] - 1, 9*f[1])
def bottom(c): return (c[1] % 288 == 0 and c[0] % 288 in (244, 82)) or (c[1] % 144 == 0 and c[0] % 144 == 91)
def hops(txt): return [((int(a), int(b)), d) for a, b, d in re.findall(r'(\d+)\+(\d+)z([<>])', txt)]
def walk(start, hs, A, S):
    """follow hops from the endpoint values `start`; returns the endpoint values reached."""
    cur = start
    for c, d in hs:
        assert bottom(c) and 0 < c[0] < A and c[1] <= S, ('helper', c)
        ent, ext = (c, up(c)) if d == '>' else (up(c), c)
        assert end(ent)[1] == cur, ('entry', c, d)
        cur = end(ext)[1]
    return cur
n = {'merged': 0, 'paid': 0, 'fork': 0}
for path in sys.argv[1:]:
    for line in open(path):
        if line.startswith('#'): continue
        row, d, r, A, S, st, nh, ev = line.rstrip('\n').split('\t')
        A, S = int(A), int(S); B = (A, S)
        lo, hi = end(B)[1], end(up(B))[1]
        if st == 'merged': assert lo == hi
        elif st == 'paid': assert walk(lo, hops(ev), A, S) == hi
        elif st == 'fork':
            m = re.match(r'fork w=(\d+)\+(\d+)z side=(\d) \| to3w-1:(.*)\| w-1:(.*)\| 9w-1:(.*)', ev)
            w = (int(m.group(1)), int(m.group(2))); side = int(m.group(3))
            arm = [lo, hi]
            assert walk(arm[side], hops(m.group(4)), A, S) == end((3*w[0] - 1, 3*w[1]))[1]
            assert walk(arm[1 - side], hops(m.group(5)), A, S) == end((w[0] - 1, w[1]))[1]
            assert walk(arm[1 - side], hops(m.group(6)), A, S) == end((9*w[0] - 1, 9*w[1]))[1]
            assert w[0] > 1
        else: continue
        n[st] += 1
print('replayed ok:', n)
