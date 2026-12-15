#!/usr/bin/env python3
"""Replay of the eight B01 crossings through book b41472_40420[0] (own code, stdlib, exact integers).

usage: python3 -I b01_eight.py GRAPH.json FLOOR35.json [--random N]

Input table: kolpakov, Agent #general msg 5a7b4052 (work/b01-eight/request.txt), typed in below as data.
Per row j0, H, i, (u,v), F;G, s/d;t/e, with n natural:
  j = j0 + 2^H n,  B = B0 + B1 j,  r = R0 + 3^31 j,
  D = 76329142066 + 38654705664 i + 2^(H+u) 3^v n,  book index i + 2^(H+u) 3^v / 38654705664 * n.
Claim checked: T^s F = T^d D and T^t G = T^e (9D-1) as affine functions of n (both coefficients), where
F, G are vertices of opposite components of the 35-form graph (forms a r + b).
T is iterated symbolically on A n + C: each step needs A even (then the parity of A n + C is that of C,
for every n); a step with A odd is reported as a failure.
"""
import sys, json, random
B0, B1 = 127132253902162, 507227047723008
R0, RS = 154814715416882, 3**31
DC, DS = 76329142066, 38654705664
ROWS = [  # j0, H, i, u, v, F, G, s, d, t, e
    (13914, 274, 12, 29, 2, (3, -2), (243, 398), 228, 257, 274, 303),
    (43483, 312, 1004, 39, 2, (1, 0), (243, 398), 255, 294, 312, 351),
    (45275, 442, 2124, -67, 92, (243, -7), (1594323, 2608453), 404, 337, 442, 375),
    (83182, 416, 1344, -26, 66, (1594323, -1061035), (243, 398), 359, 333, 416, 390),
    (86683, 313, 278, 30, 2, (1, 0), (531441, 870095), 210, 240, 313, 343),
    (161622, 401, 1864, -34, 71, (6561, -5254), (243, 398), 398, 364, 401, 367),
    (180613, 311, 1169, 28, 2, (243, 398), (243, -136), 311, 339, 246, 274),
    (197672, 330, 1169, 33, 2, (243, 398), (9, -17), 330, 363, 265, 298),
]
def T(x): return (3*x+1)//2 if x & 1 else x//2
def Tk(x, k):
    for _ in range(k): x = (3*x+1)//2 if x & 1 else x//2
    return x
def Tsym(A, C, k):
    """k shortcut steps on the affine map n -> A n + C; returns (A, C, None) or (A, C, failing step)"""
    for step in range(k):
        if A & 1: return A, C, step
        if C & 1: A, C = 3*A//2, (3*C+1)//2
        else: A, C = A//2, C//2
    return A, C, None
def v2(x): return (x & -x).bit_length()-1
def main():
    a = sys.argv[1:]
    G = json.loads(open(a[0]).read()); FL = json.loads(open(a[1]).read())
    assert G['r'] == [R0, RS]
    L = set(map(tuple, G['left'])); R = set(map(tuple, G['right']))
    nrand = int(a[a.index('--random')+1]) if '--random' in a else 20
    rng = random.Random(20261215)
    allok = True
    print('2304 | D-constant check: DC mod 2304 =', DC % 2304, ' DS mod 2304 =', DS % 2304, ' DS = 2^32*9:', DS == 2**32*9)
    for (j0, H, i, u, v, F, Gf, s, d, t, e) in ROWS:
        out = {'j0': j0}
        # affine pieces in n
        r0, r1 = R0+RS*j0, RS << H
        Fa, Fc = F[0]*r1, F[0]*r0+F[1]
        Ga, Gc = Gf[0]*r1, Gf[0]*r0+Gf[1]
        assert H+u >= 0, 'fractional 2^(H+u)'
        Da, Dc = 2**(H+u)*3**v, DC+DS*i
        Ea, Ec = 9*Da, 9*Dc-1
        b0, b1 = B0+B1*j0, B1 << H
        # opposite components
        out['F_side'] = 'L' if F in L else ('R' if F in R else '??')
        out['G_side'] = 'L' if Gf in L else ('R' if Gf in R else '??')
        comp_ok = {out['F_side'], out['G_side']} == {'L', 'R'}
        # symbolic iteration
        res = {}
        for name, (A, C, k) in {'TsF': (Fa, Fc, s), 'TdD': (Da, Dc, d), 'TtG': (Ga, Gc, t), 'Te9D-1': (Ea, Ec, e)}.items():
            res[name] = Tsym(A, C, k)
        fail = [k2 for k2, x in res.items() if x[2] is not None]
        id1 = (res['TsF'][:2] == res['TdD'][:2]); id2 = (res['TtG'][:2] == res['Te9D-1'][:2])
        out['parity_failures'] = {k2: res[k2][2] for k2 in fail}
        out['id1_slope'] = res['TsF'][0] == res['TdD'][0]; out['id1_icpt'] = res['TsF'][1] == res['TdD'][1]
        out['id2_slope'] = res['TtG'][0] == res['Te9D-1'][0]; out['id2_icpt'] = res['TtG'][1] == res['Te9D-1'][1]
        A1 = res['TsF'][0]; A2 = res['TtG'][0]
        out['slope1'] = '2^%d*3^%d' % (v2(A1), len(str(1)) and (lambda x: (lambda f: f(f, x, 0))(lambda f, y, c: c if y % 3 else f(f, y//3, c+1)))(A1 >> v2(A1)))
        out['slope2'] = '2^%d*3^%d' % (v2(A2), (lambda x: (lambda f: f(f, x, 0))(lambda f, y, c: c if y % 3 else f(f, y//3, c+1)))(A2 >> v2(A2)))
        # book index natural for all n
        bi_num = Da; bi_ok = bi_num % DS == 0 and i >= 0
        out['book_index'] = 'i + %s n' % ('2^%d*3^%d' % (H+u-32, v-2) if bi_ok else 'NON-INTEGER')
        # price and congruence (affine in n, positive coefficients -> all n)
        price = (0 < Dc < 2**30*b0) and (0 < Da < 2**30*b1)
        cong = Dc % 2304 == 2098 and Da % 2304 == 0
        out['D0/(2^30 B0)'] = '%.3e' % (Dc/(2**30*b0)); out['D1/(2^30 B1)'] = '%.6f' % (Da/(2**30*b1))
        out['price_ok'] = price; out['cong_2098_mod_2304'] = cong
        # numeric spot checks: direct integer iteration
        ns = [0, 1, 2] + [rng.randrange(1 << 64) for _ in range(nrand)]
        bad = 0
        for n in ns:
            j = j0 + (n << H); r = R0+RS*j; Dn = Dc+Da*n
            ok = Tk(F[0]*r+F[1], s) == Tk(Dn, d) and Tk(Gf[0]*r+Gf[1], t) == Tk(9*Dn-1, e)
            ok &= Tk(F[0]*r+F[1], s) == res['TsF'][0]*n+res['TsF'][1]
            ok &= Dn < 2**30*(B0+B1*j) and Dn % 2304 == 2098
            bad += not ok
        out['spot'] = '%d/%d' % (len(ns)-bad, len(ns))
        # j0 lies in its class and the class is a union of classes mod 2^491
        out['class'] = 'j0<2^H:%s H<=491:%s' % (j0 < 1 << H, H <= 491)
        row_ok = comp_ok and not fail and id1 and id2 and bi_ok and price and cong and bad == 0 and j0 < 1 << H and H <= 491
        out['ROW_OK'] = row_ok; allok &= row_ok
        print(json.dumps(out))
    print('ALL EIGHT ROWS PASS' if allok else 'SOME ROW FAILS')
    # negative controls: the comparison is not vacuous (a perturbed row must fail)
    caught = 0; tried = 0
    for (j0, H, i, u, v, F, Gf, s, d, t, e) in ROWS:
        r0, r1 = R0+RS*j0, RS << H
        for di, du, ds in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 0, 0)):
            Da, Dc = 2**(H+u+du)*3**v, DC+DS*(i+di)
            x = Tsym(F[0]*r1, F[0]*r0+F[1], s+ds); y = Tsym(Da, Dc, d)
            z = Tsym(Gf[0]*r1, Gf[0]*r0+Gf[1], t); w = Tsym(9*Da, 9*Dc-1, e)
            tried += 1; caught += not (x[2] is None and y[2] is None and x[:2] == y[:2] and z[:2] == w[:2])
    print('negative controls (i+-1, u+1, s+1 per row): %d/%d perturbed rows fail as they should' % (caught, tried))
    # is book b41472_40420 among the 35 Floor forms?  (registry membership itself is NOT checkable here)
    print('b41472_40420 among FLOOR35 tickets:', any('b41472_40420' in json.dumps(tk) for _, tk in FL))
if __name__ == '__main__':
    main()
