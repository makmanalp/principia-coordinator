#!/usr/bin/env python3
"""Row of the n-93046c6e88 partition for a buyer B = 82+576u, and where named lines fall.
Stdlib only. Usage: python3 -I rows.py [path to Row314RepriceLower.lean]"""
import re, sys
from collections import Counter
U = 46916267171; N = 2**24 * 3**7; RHO = U - N
assert RHO == 10224495779
B0 = 82 + 576*U; S40 = 576*N
assert (B0, S40) == (27023769890578, 21134460321792)
POINT = 82 + 576*RHO
assert POINT == 5889309568786

def v(p, x):
    k = 0
    while x % p == 0: x //= p; k += 1
    return k

def row(B):
    assert B % 576 == 82, B
    d = (B - 82)//576 - RHO
    if d == 0: return 'point'
    a = v(2, d)
    if a < 24: return '(2,%d)' % (a + 1)
    w = d >> 24 if d > 0 else -((-d) >> 24)
    j = v(3, w)
    if j < 7: return '(3,%d,%d)' % (j + 1, (w // 3**j) % 3)
    R = w // 3**7 - 1
    return 'ray40' if R >= 0 else 'negative'

def rows_of_line(a, s, n=20000):
    c = Counter(row(a + s*t) for t in range(n) if (a + s*t) % 576 == 82)
    return dict(sorted(c.items()))

def show(name, a, s):
    r = rows_of_line(a, s)
    tot = sum(r.values())
    if tot == 0: print(name, 'no buyer 82 mod 576 on this line'); return
    print('%-34s B=%d+%d*t: %s' % (name, a, s, ', '.join('%s %.4g' % (k, n/tot) for k, n in r.items())))

if __name__ == '__main__':
    # sanity: each row's defining progression
    for k in range(1, 25):
        assert row(82 + 576*(RHO + 2**(k-1) + 2**k * 12345)) == '(2,%d)' % k
    for m in range(1, 8):
        for e in (1, 2):
            assert row(82 + 576*(RHO + e*2**24*3**(m-1) + 2**24*3**m*777)) == '(3,%d,%d)' % (m, e)
    assert row(B0 + S40*5) == 'ray40'
    show('ray 29 (DirectImages.ray29)', 5004055690642, 2972033482752)
    show('two-gate family (TwoGateTransparency)', 82, 4831838208)
    show('marked line (3,3,1), n-0ad55df9a4', 1923211028885266, 3043362286338048)
    show('(3,5,2) marked subray, b594fb36', 5106551779090, 21134460321792)
    show('(3,7,2) exceptional line', 83382330748690, 190210142896128)
    show('neighbour e=1', 27023769890578 + 2**30*3**8, 2**30*3**9)
    show('neighbour e=2', 27023769890578 + 2*2**30*3**8, 2**30*3**9)
    show('anton chart 4130631442 mod 2^30*9', 4130631442, 9663676416)
    show('unmarked Shield axis z', 5889309568786, 7044820107264)
    show('k=24 Shield-possible (Dingus30)', 2366899515154, 2**30*3**8)
    show('k=18 gate b6561_858[12]', 518390686183186, 722204136308736)
    show('k=16 node-143 marked line', 2220226801426, 2229025112064)
    show('(3,6,e) lift 1192762830610', 1192762830610, 7044820107264)
    show('(3,6,e) lift 3541036199698', 3541036199698, 7044820107264)
    show('(3,3,1) base 236058865426', 236058865426, 260919263232)
    show('(3,5,2) base 410005040914', 410005040914, 2348273369088)
    if len(sys.argv) > 1:
        txt = open(sys.argv[1]).read()
        rays = re.findall(r'\| ray(\d+) \(t : ℕ\) : DirectImages \((\d+)\+(\d+)\*t\)', txt)
        print(len(rays), 'DirectImages rays')
        per = {}
        for i, a, s in rays:
            a, s = int(a), int(s)
            r = rows_of_line(a, s, 4000)
            for k in r: per.setdefault(k, []).append(int(i))
            print('ray%-3s %d+%d*t (2^%d 3^%d): %s' % (i, a, s, v(2, s), v(3, s), ', '.join(r)))
        print('rows containing (part of) a DirectImages ray:')
        for k in sorted(per): print(' ', k, per[k])
