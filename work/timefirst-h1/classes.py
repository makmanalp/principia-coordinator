"""For calls with g = v3(D1)-v3(B1) < 0: count classes r mod 2^J (J fixed) on which a straight two-arm
return T^A D = T^(A+dl) B, T^A(9D-1) = T^(A+dl)(9B-1) holds (values > 2).  Flipped pairings cannot pay both
orientations when g >= -1... we test them too and report."""
import json, sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from contacts_lib import end, v
J = int(sys.argv[2]); nodes = json.load(open(sys.argv[1])); S = 1 << J; g = -1; tot = 0
for P in 'ABCDEFG':
    for i, n in enumerate(nodes[P]):
        g += 1
        D0 = 244 + 576 * n['seed']; D1 = 576 * n['period']
        for k, e in enumerate(n['edges']):
            if not (e['c0'] % 576 == 82 and e['ref'] is None): continue
            B0, B1 = e['c0'], e['c1']
            gap = v(D1, 3) - v(B1, 3)
            if gap >= 0: continue
            for pair in ('straight', 'flip'):
                Ylo, Yhi = ((B0, B1), (9*B0-1, 9*B1)) if pair == 'straight' else ((9*B0-1, 9*B1), (B0, B1))
                cnt = 0; first = None
                for r in range(S):
                    ok = True
                    for X, Y in (((D0, D1), Ylo), ((9*D0-1, 9*D1), Yhi)):
                        x0, x1 = X[0] + X[1]*r, X[1]*S; y0, y1 = Y[0] + Y[1]*r, Y[1]*S
                        A = v(x1, 2); Bc = A + v(y1, 2) - v(x1, 2)
                        if Bc < 0: ok = False; break
                        ex = end(x0, x1, A); ey = end(y0, y1, Bc)
                        if ex[:2] != ey[:2] or ex[0] <= 2: ok = False; break
                    if ok:
                        cnt += 1; first = first if first is not None else r
                if cnt:
                    tot += cnt
                    print(P, 'node', g, 'pos', k + 1, 'of', len(n['edges']), 'g', gap, pair, 'classes mod 2^%d:' % J, cnt, 'first r', first)
print('total classes', tot, 'of', S, 'per call')
