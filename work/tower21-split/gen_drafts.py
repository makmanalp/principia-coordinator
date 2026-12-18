#!/usr/bin/env python3
"""Dingus131: constants for the Lean drafts (DRAFTS.md).  Python stdlib.
(1) merge cells 35, 36: one affine word of h+54 letters for each arm, same output.
(2) cell 78: the cashed leaves of depth D <= XMAX; per leaf the hypothesis (3^59 w) % 2^(50+D) = RR and the
    constants of `step_of_lower` (n, M, c, x, y) with M = 2^78 * 2^(50+D).
Every constant is re-checked on exact integers (three members per row).  usage: gen_drafts.py [XMAX=8]"""
import sys, json
from split import setup, fixed_word, tree, T, Tn, K, R, t
def run(n, a, d):
    for _ in range(n):
        if d % 2: return None
        if a % 2 == 0: a, d = a // 2, d // 2
        else: a, d = (3 * a + 1) // 2, 3 * (d // 2)
    return a, d
out = {'merge': {}, 'leaves78': []}
for h in (35, 36):
    M = 1 << (h + 50); inv = pow(pow(3, h - 19), -1, 1 << 50); wr = (inv * R) % (1 << 50)
    c = (((1 << h) * wr - 17) * pow(243, -1, M)) % M
    lo = run(h + 54, 10 + 144 * c, 144 * M); up = run(h + 54, 89 + 1296 * c, 1296 * M)
    assert lo is not None and lo == up, h
    for q in range(3):
        k = c + M * q; B = 10 + 144 * k; assert (243 * k + 17) % (1 << h) == 0
        w = (243 * k + 17) >> h; assert (3 ** (h - 19) * w) % (1 << 50) == R
        assert Tn(B, h + 54) == Tn(9 * B - 1, h + 54) == lo[0] + lo[1] * q
    out['merge'][h] = dict(n=h + 54, M='2^%d*2^50' % h, inv=inv, wr=wr, c=c, x=lo[0], y=lo[1])
    print("merge h=%d: n=%d wr=%d c=%d x=%d y=%d" % (h, h + 54, wr, c, lo[0], lo[1]))
X = int(sys.argv[1]) if len(sys.argv) > 1 else 8
h = 78; cc = setup(h); word, ratios, best, v, dv = fixed_word(cc); leaves, _ = tree(cc, v, dv, X)
share = 0
for D, r, vv, dd in sorted(leaves):
    n0 = r; w = cc['w0'] + cc['step'] * n0
    mod = 1 << (50 + D); RR = (3 ** 59 * w) % mod; assert RR % (1 << 50) == R
    wr = w % mod; inv = pow(pow(3, 59), -1, mod); assert (inv * RR) % mod == wr
    M = (1 << 78) * mod; c = (((1 << 78) * wr - 17) * pow(243, -1, M)) % M
    n = 78 + 4 + 50 + D; res = run(n, 10 + 144 * c, 144 * M); assert res is not None
    x, y = res; assert K * x <= 10 + 144 * c and K * y <= 144 * M and x > 0
    for q in range(3):
        k = c + M * q; B = 10 + 144 * k; w2 = (243 * k + 17) >> 78
        assert (243 * k + 17) % (1 << 78) == 0 and (3 ** 59 * w2) % mod == RR and Tn(B, n) == x + y * q and K * Tn(B, n) <= B
    out['leaves78'].append(dict(D=D, rho=(RR - R) >> 50, RR=RR, inv=inv, wr=wr, c=c, n=n, x=x, y=y)); share += 2.0 ** -D
print("cell 78: %d leaves of depth <= %d, share %.4f of the class; (D, rho) with (3^59 w) %% 2^(50+D) = R + 2^50*rho:" % (len(leaves), X, share))
print(' '.join('(%d,%d)' % (l['D'], l['rho']) for l in out['leaves78']))
json.dump(out, open('consts_split.json', 'w'))
