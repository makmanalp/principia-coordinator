#!/usr/bin/env python3
"""Which old-price lines lie inside the two progressions that WalletBottomFork pays in Lean at V J?
high  : B = 16019218 mod 18874368 (= 2^21*9)      (WalletBottomFork.high)
ray29 : B = 671122 mod 1179648   (= 2^17*9)        (WalletBottomFork.ray29)
A line a + s t is inside a class r mod m iff a % m == r and s % m == 0; it misses it iff (a - r) % gcd(s, m) != 0.
Exact integers, stdlib only."""
from math import gcd
HI = (16019218, 18874368); R29 = (671122, 1179648)
RHO = 10224495779
def rel(a, s, cls):
    r, m = cls
    if a % m == r and s % m == 0: return 'inside'
    if (a - r) % gcd(s, m): return 'disjoint'
    return 'meets (part)'
def bottom(a, s):
    if s % 288 == 0 and a % 288 in (244, 82): return 'Bottom %d mod 288' % (a % 288)
    if s % 144 == 0 and a % 144 == 91: return 'Bottom 91 mod 144'
    return 'not Bottom as a line (a mod 288 = %d)' % (a % 288)
rows = [('(2,%d)' % k, 82 + 576*((RHO + 2**(k-1)) % 2**k), 576*2**k) for k in range(1, 25)]
for m in range(1, 8):
    for e in (1, 2):
        rows.append(('(3,%d,%d)' % (m, e), 82 + 576*(RHO + e*2**24*3**(m-1)), 576*2**24*3**m))
rows.append(('point', 82 + 576*RHO, 0))
rows.append(('ray40', 27023769890578, 21134460321792))
named = [
 ('line (3,7,2) n=2 mod 9, Row314LineNineClosed.supports', 83382330748690, 190210142896128),
 ('k=18 Shield sub-ray (affine k18c)', 12795861003431698, 2**29*3**16),
 ('k=18 gate ray b6561_858[12]', 518390686183186, 722204136308736),
 ('k=24 gate ray (affine k24a)', 2366899515154, 2**30*3**8),
 ('k=24 Shield line (affine k24b)', 178487402196754, 2**30*3**11),
 ('k=16 node-143 marked line', 2220226801426, 2229025112064),
 ('common axis ray 40 + neighbours (n-38a5096c2a)', 5889309568786, 7044820107264),
 ('power-of-two neighbour (n-5435e52a10)', 909405970, 1073741824),
 ('marked line (3,3,1) (M331 buyer)', 1923211028885266, 3043362286338048),
 ('M331 owner O(s)', 23186861362, 36691771392),
 ('ray 29 (DirectImages.ray29)', 5004055690642, 2972033482752),
 ('Hart wider class (2,9)', 757897391890, 2087354105856),
 ('two-gate family (2,1)', 82, 4831838208),
]
print('%-56s %-22s %-14s %-14s' % ('line', 'floor', 'vs high', 'vs ray29'))
for n, a, s in rows + named:
    print('%-56s %-22s %-14s %-14s' % (n, bottom(a, s), rel(a, s, HI), rel(a, s, R29)))
# every (2,k), k >= 16, every ternary row, the point and ray 40 inside high; no (2,k), k <= 15, meets it
for n, a, s in rows:
    k = int(n[3:-1]) if n.startswith('(2,') else 99
    assert (rel(a, s, HI) == 'inside') == (k >= 16), n
print('row check ok: high = union of rows (2,k) k>=16, (3,m,e), point, ray 40 (and nothing of k<=15)')
# u* = -104/729 (Hart): row of the address, by its residue mod 2^24
u = (-104 * pow(729, -1, 2**40)) % 2**40
d = (u - RHO) % 2**40
v = (d & -d).bit_length() - 1
print('Hart address u* = -104/729: v2(u* - rho) = %d, row (2,%d); B* mod 2^30*9 = %d' % (v, v + 1, (82 + 576*u) % (2**30*9)))
