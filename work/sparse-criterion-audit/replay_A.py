#!/usr/bin/env python3
"""Own replay of Appendix A of 'Sparse failures of orbit comparisons' (n-4288a9e6f3).
Rows typed in from the PDF text (data only). Exact integers, stdlib only.
Checks: (1) each of 34 words takes the affine form Bx+s to lx+c using only the rules
d: x->2x, t: x->3x, o: x->3x+1 (only if form is always coprime to 6), a: x->27x+1 and inverses h j i b;
(2) numeric cross-check of each word at x=0..59; (3) l<B and 0<=c<l; (4) every reduction of (b*m, m*j+r),
b in {2,3,6}, lands on one of the 144 coordinates; (5) three zero digits in base 6 synchronize: 144 -> 24 -> 5 -> 1 = {(1,0)}."""
from math import gcd
ROWS = """32 1 27 1 ahhohohdddbohhhh
32 3 9 1 ahohhohohdddbjohohdddbohhhh
32 5 27 4 ahhhdidddiahhhhddidiahohhhhb
32 7 9 2 tahhhohdddddiddbohhohohdddbohhhhhhh
32 9 24 7 ahhohhhdddddddbohhhohhohohdddbj
32 11 3 1 ahohhhhb
32 13 27 11 ahhhhh
32 15 27 13 ahohohhohdddididddbohhhhhohh
32 17 24 13 ahhohohhddddbohhhohdddb
32 19 27 16 ttahohhhhb
32 21 27 17 ahhhdiahohohdddddddddbjjohhhhohhhhhdididddiahhhhddididdiahhohhohhb
32 23 18 13 tahhhohhddddddiddbohhohohdddbohhhhhh
32 25 9 7 tahohhhhb
32 27 27 23 ahohhhohdddbohhh
32 29 9 8 ahhhhddidiahohhhdiddiddidddiahhhhhhohhb
32 31 27 26 tahhhhddididdiahhohhohhb
27 1 1 0 b
27 2 18 1 di
27 4 8 1 ddidddiahhhhhdiddb
27 5 16 3 daddddidbohohhohhohdddidbjj
27 7 4 1 ddb
27 8 18 5 di
27 10 3 1 ddiddiahhohohdddbohhhdiddiddddiahhhdiahohhhhbb
27 11 18 7 di
27 13 24 11 ddidi
27 14 2 1 db
27 16 12 7 ddddiddittahhohhohhbdidb
27 17 18 11 di
27 19 16 11 ddiddddiahhhdidddidddiahhhhhdddiahhhhhhohhbdddidb
27 20 18 13 di
27 22 16 13 ddddb
27 23 6 5 dddiahhhdididdiddiahhohohdddbohhhhhdb
27 25 16 15 addddidbjohhohohhddddbj
27 26 18 17 di"""
def cop6(al, be):  # form al*x+be coprime to 6 for every integer x
    return al % 6 == 0 and be % 6 in (1, 5)
def step(op, al, be):
    if op == 'd': return 2*al, 2*be
    if op == 't': return 3*al, 3*be
    if op == 'a': return 27*al, 27*be + 1
    if op == 'o':
        assert cop6(al, be), ('o precondition', al, be); return 3*al, 3*be + 1
    if op == 'h':
        assert al % 2 == 0 and be % 2 == 0, ('h', al, be); return al//2, be//2
    if op == 'j':
        assert al % 3 == 0 and be % 3 == 0, ('j', al, be); return al//3, be//3
    if op == 'i':
        assert al % 3 == 0 and (be-1) % 3 == 0, ('i', al, be)
        a2, b2 = al//3, (be-1)//3
        assert cop6(a2, b2), ('i postcondition', a2, b2); return a2, b2
    if op == 'b':
        assert al % 27 == 0 and (be-1) % 27 == 0, ('b', al, be); return al//27, (be-1)//27
    raise ValueError(op)
def numstep(op, y):   # same rule on a single integer, independent of the affine bookkeeping
    if op == 'd': return 2*y
    if op == 't': return 3*y
    if op == 'a': return 27*y+1
    if op == 'o': assert gcd(y, 6) == 1; return 3*y+1
    if op == 'h': assert y % 2 == 0; return y//2
    if op == 'j': assert y % 3 == 0; return y//3
    if op == 'i': assert (y-1) % 3 == 0 and gcd((y-1)//3, 6) == 1; return (y-1)//3
    if op == 'b': assert (y-1) % 27 == 0; return (y-1)//27
row = {}; nid = 0; counts = {}
for line in ROWS.splitlines():
    B, s, l, c, w = line.split(); B, s, l, c = int(B), int(s), int(l), int(c)
    al, be = B, s
    for op in w:
        al, be = step(op, al, be); assert al > 0 and be >= 0
        counts[op] = counts.get(op, 0) + 1
    assert (al, be) == (l, c), (B, s, al, be, l, c)
    for x in range(60):
        y = B*x + s
        for op in w: y = numstep(op, y)
        assert y == l*x + c
    assert l < B and 0 <= c < l
    row[(B, s)] = (l, c); nid += len(w)
assert sorted(s for (B, s) in row if B == 32) == list(range(1, 32, 2))
assert sorted(s for (B, s) in row if B == 27) == [s for s in range(27) if s % 3]
print("rows ok:", len(row), "identities:", nid, "by letter:", dict(sorted(counts.items())))
def reduce(u, v):
    steps = 0
    while True:
        g = gcd(u, v); u //= g; v //= g
        assert set(pf for pf in (2, 3) if g % pf == 0) | {1} and g == 2**((g & -g).bit_length()-1) * 3**sum(1 for k in range(1, 40) if g % 3**k == 0)
        if u % 32 == 0: B = 32
        elif u % 27 == 0: B = 27
        else:
            assert 144 % u == 0 and 0 <= v < u and gcd(u, v) == 1, (u, v); return (u, v), steps
        q, s = divmod(v, B); l, c = row[(B, s)]
        u, v = l*u//B, l*q + c; steps += 1
coords = [(m, r) for m in range(1, 145) if 144 % m == 0 for r in range(m) if gcd(m, r) == 1]
assert len(coords) == 144 and (1, 0) in coords
mx = 0
for b in (2, 3, 6):
    for j in range(b):
        for (m, r) in coords:
            (res, st) = reduce(b*m, m*j + r); assert res in coords; mx = max(mx, st)
print("all D_{b,j}, b in {2,3,6}: closed on the 144 coordinates; max row applications in one reduction:", mx)
S = set(coords); sizes = [len(S)]
for _ in range(3):
    S = {reduce(6*m, r)[0] for (m, r) in S}; sizes.append(len(S))
print("zero-digit synchronization sizes:", sizes, "final:", sorted(S))
assert sizes == [144, 24, 5, 1] and S == {(1, 0)}
print("APPENDIX A REPLAY: PASS")
