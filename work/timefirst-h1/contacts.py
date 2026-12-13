"""Search two-arm affine contacts D -> B beyond the landed chain, for the 1,970 calls.
Lemma (paper): if T^a X(u) = T^b Y(u) as affine forms (2^a | X1, 2^b | Y1), then
  oY - oX = v3(X1) - v3(Y1)  and  b - a = v2(Y1) - v2(X1)   (odd parts of slopes equal).
So the clock offset is forced; contact at (a,b) persists at (a+t,b+t): test at the maximal clocks.
On u = r + 2^j w (j <= JMAX) test: T^A D = T^(A+dl) B and T^A(9D-1) = T^(A+dl)(9B-1) (straight), and the
flipped pairing D~9B-1, 9D-1~B; record classes with both arms in contact and contact values > 2."""
import json, sys
def T(n): return n >> 1 if n % 2 == 0 else (3 * n + 1) >> 1
def end(c0, c1, j):
    o = 0; x = c0
    for _ in range(j):
        if x & 1: o += 1
        x = T(x)
    return x, c1 * 3**o >> j, o
def v(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
JMAX = int(sys.argv[2]); nodes = json.load(open(sys.argv[1]))
res = []; g = 0
for P in 'ABCDEFG':
    for i, n in enumerate(nodes[P]):
        D0 = 244 + 576 * n['seed']; D1 = 576 * n['period']
        for r_, e in enumerate(n['edges']):
            if not (e['c0'] % 576 == 82 and e['ref'] is None): continue
            B0, B1 = e['c0'], e['c1']
            d0, d1 = D0, D1
            if e['c1'] % 576 == 288: B1 = 2 * B1; d1 = 2 * D1  # height-one half: u = 2w, reparametrize BOTH forms
            for pair in ('straight', 'flip'):
                Xlo, Xhi = (d0, d1), (9 * d0 - 1, 9 * d1)
                Ylo, Yhi = ((B0, B1), (9 * B0 - 1, 9 * B1)) if pair == 'straight' else ((9 * B0 - 1, 9 * B1), (B0, B1))
                found = None
                for j in range(JMAX + 1):
                    S = 1 << j
                    for rr in range(S):
                        ok = True; info = []
                        for X, Y in ((Xlo, Ylo), (Xhi, Yhi)):
                            x0, x1 = X[0] + X[1] * rr, X[1] * S; y0, y1 = Y[0] + Y[1] * rr, Y[1] * S
                            dl = v(y1, 2) - v(x1, 2); A = v(x1, 2); Bc = A + dl
                            if Bc < 0 or Bc > v(y1, 2): ok = False; break
                            ex = end(x0, x1, A); ey = end(y0, y1, Bc)
                            if ex[:2] != ey[:2] or ex[0] <= 2: ok = False; break
                            info.append((A, Bc, ey[2] - ex[2]))
                        if ok: found = (j, rr, info); break
                    if found: break
                if found:
                    res.append(dict(page=P, gnode=g, pos=r_ + 1, D=(d0, d1), B=(B0, B1), pair=pair, j=found[0], r=found[1], arms=found[2],
                                    gap=v(d1, 3) - v(B1, 3)))
        g += 1
json.dump(res, open(sys.argv[3], 'w'))
print('two-arm contacts found (j<=%d):' % JMAX, len(res))
for x in res[:20]: print(x)
