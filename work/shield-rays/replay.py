#!/usr/bin/env python3
"""(3) Replay of the ray-40 helper pool of n-701f926494 on other buyer rays.
Each pool helper is f(R) = a + s R on ray 40, B(R) = B0 + B1 R.  As a function of the buyer it is
    f = a + lam*(B - B0),  lam = s/B1 = 2^(i-30) 3^(j-9).
On another ray B'(R) = b' + s' R we take the same affine function of the buyer and test the checker's helper premises
in the checker's order.  Reported: the first failing premise per helper.  Stdlib, exact rationals.
Usage: python3 -I replay.py LEAN_DIR pool.b64"""
import sys, os, re, json, lzma, base64
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from collections import Counter
from common import *
D = sys.argv[1]
raw = lzma.decompress(base64.b64decode(open(sys.argv[2]).read()))
t, m, cols = json.loads(raw); assert (t, m) == (0, 1)
B0, B1 = 27023769890578, 21134460321792
img = direct_images(D); inside = interior_books(D)
gate = r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩'
def parse(glob, kind, pat):
    books = {}
    for path in sorted(__import__('pathlib').Path(D).glob('Row314' + glob + '.lean')):
        for k, rhs in re.findall(r'def (\w+) : List ' + kind + r' := \[([^\n]+)', path.read_text()):
            books[k] = [tuple(map(int, x)) for x in re.findall(pat, rhs)]
    return books
cheap = parse('JointCheapData[0-9]*', 'Gate', gate)
direct = {int(i): (int(a), int(s)) for i, a, s in re.findall(r'\| gate(\d+) \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)', read(D, 'DirectSupport'))}
pool = []
for i, j, d, tag in zip(*cols):
    s = 2**i * 3**j; a = d + s * B0 // B1
    if tag[0] == 'I': cat = inside[tag[1]][tag[2]][:2]
    elif tag[0] == 'R': cat = direct[tag[1]]
    elif tag[0] == 'P': cat = cheap[tag[1]][tag[2]]
    else: cat = (82 + 288*127, 288*288)
    assert (a - cat[0]) % cat[1] == 0 and s % cat[1] == 0
    pool.append((a, s, tag[0], cat))
def first_fail(a, s, tagc, cat, bp, sp):
    lam = Fr(s, B1); A = a + lam * (bp - B0); S = lam * sp
    if A.denominator != 1 or S.denominator != 1: return '0 integer'
    A, S = int(A), int(S)
    if not (A > 0 and A % 9 == 1 and S % 9 == 0): return '1 positive, 1 mod 9'
    if not (A < 2**30 * bp and S <= 2**30 * sp): return '2 budget f < 2^30 B'
    if (A - 2098) % 2304 or S % 2304: return '3 f = 2098 mod 2304'
    for h, p in [(1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184)]:
        if (A - h) % gcd(S, p) == 0: return '4 avoids Raised etc (%d mod %d)' % (h, p)
    if (A - cat[0]) % cat[1] or S % cat[1] or (tagc in 'RPF' and A < cat[0]): return '5 catalogue ray (%s)' % tagc
    if S % 9437184: return '6 slope = 0 mod 2^20*9'
    return 'ok (first-level premises; footmatch of P/F not replayed)'
def rho(u_mod, mod):                       # off-ray rays of n-93046c6e88
    return 82 + 576 * u_mod, 576 * mod
U40 = (B0 - 82) // 576; N = 2**24 * 3**7; r0 = U40 % N
tests = [('ray40 itself', (B0, B1))] + [('DirectImages ray%d' % k, img[k]) for k in (37, 41, 31, 35, 42)]
tests += [('off-ray (3,7,1): R in 1/3+Z', rho((r0 + 2**24 * 3**6) % N, N)), ('off-ray (3,7,2): R in 2/3+Z', rho((r0 + 2 * 2**24 * 3**6) % N, N)),
          ('off-ray (3,6,1): R in 1/9+Z/3', rho((r0 + 2**24 * 3**5) % (N // 3), N // 3)),
          ('off-ray (2,24): R in 1/2+Z (2-adic)', rho((r0 + 2**23) % 2**24, 2**24)), ('off-ray (2,20)', rho((r0 + 2**19) % 2**20, 2**20))]
for name, (bp, sp) in tests:
    c = Counter(first_fail(a, s, tg, cat, bp, sp) for a, s, tg, cat in pool)
    print('%s  B = %d + %s R;  v2(b-B0) = %s, v3(b-B0) = %s' % (name, bp, fac(sp), v(bp - B0, 2) if bp != B0 else 'inf', v(bp - B0, 3) if bp != B0 else 'inf'))
    for k, n in sorted(c.items()): print('    ', n, k)
# per-helper modulus: the buyers B = B0 mod M_f on which helper f keeps premises 0,1,3,5,6 (2- and 3-adic exponents)
need2 = Counter(); need3 = Counter()
for a, s, tg, cat in pool:
    i, j = v(s, 2), v(s, 3)
    e2 = max(8, 20, v(cat[1], 2)) - (i - 30)        # need v2(lam*(B-B0)) >= max(v2 2304, v2 9437184, v2 y)
    e3 = max(2, v(cat[1], 3)) - (j - 9)             # need v3(lam*(B-B0)) >= max(2, v3 y)
    need2[e2] += 1; need3[e3] += 1
print('exponent e2 with: premises hold on B = B0 mod 2^e2 (2-part); histogram', sorted(need2.items()))
print('exponent e3 (3-part); histogram', sorted(need3.items()))
