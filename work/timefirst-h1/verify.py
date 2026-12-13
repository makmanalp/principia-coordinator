"""Brute-force replay of the two-arm returns with g = v3(D1)-v3(B1) < 0 found by contacts.py:
for u = r + 2^j w, w < W: T^A D = T^Bc B, T^A(9D-1) = T^Bc(9B-1), contact value > 2, and the actual
full-orbit odd counts satisfy o(B) - o(D) = g and o(9B-1) - o(9D-1) = g (both arms reach 1 here)."""
import json, sys
def T(n): return n >> 1 if n % 2 == 0 else (3 * n + 1) >> 1
def it(n, k):
    o = 0
    for _ in range(k):
        if n & 1: o += 1
        n = T(n)
    return n, o
def oh(n):
    o = h = 0
    while n != 1:
        if n & 1: o += 1
        n = T(n); h += 1
    return o, h
r = json.load(open(sys.argv[1])); W = int(sys.argv[2])
for x in r:
    if x['gap'] >= 0: continue
    (d0, d1), (b0, b1) = x['D'], x['B']; S = 1 << x['j']; fails = 0
    (A1, B1c, _), (A2, B2c, _) = x['arms']
    for w in range(W):
        u = x['r'] + S * w; D = d0 + d1 * u; B = b0 + b1 * u
        assert B % 576 == 82 and D % 576 == 244
        for (X, Y, a, b) in ((D, B, A1, B1c), (9 * D - 1, 9 * B - 1, A2, B2c)):
            ex, ox = it(X, a); ey, oy = it(Y, b)
            if ex != ey or ex <= 2: fails += 1; continue
            if w < 300:
                (OX, HX), (OY, HY) = oh(X), oh(Y)
                if OY - OX != x['gap'] or HY - HX != b - a: fails += 1
    print(x['page'], 'node', x['gnode'], 'pos', x['pos'], 'u = %d + %d w' % (x['r'], S),
          'D = %d + %d w' % (d0 + d1 * x['r'], d1 * S), 'B = %d + %d w' % (b0 + b1 * x['r'], b1 * S),
          'clocks', x['arms'], 'g', x['gap'], 'B<D' if b0 + b1 * x['r'] < d0 + d1 * x['r'] and b1 <= d1 else 'B>D',
          'replay w<%d fails %d' % (W, fails))
