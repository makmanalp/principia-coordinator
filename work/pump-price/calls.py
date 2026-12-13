#!/usr/bin/env python3
"""Relay vs the calls D -> B into height one (Pandoro60, backlog #133).  Stdlib, exact.
Usage: python3 -I calls.py ../pump/families_L22.tsv ../timefirst-h1/calls_timefirst.tsv [MMAX=20] > calls_L22.txt

Calls: D = D0 + D1 u, B = B0 + B1 u (1,970 primitive height-one calls; DoC's list, re-derived in n-e0886c483b).
On a relay cell (family f, lap m) of B: c = I + slope*B exactly (orient 0: c = T^n B; orient 1: c = (T^n B + 1)/9).
The cell is a class of u; split it into 64 sub-classes by u, on each c mod 576 is constant; test for every u of
the sub-class (affine in the class variable, so: at the least element and on the slopes):
  face:   c < D                        (D's price is D: every D here is = 244 mod 288, a Fixed Bottom class)
  VJ:     price_VJ(c) < D with price_VJ(c) = c on Bottom c, <= kappa(c)*c otherwise (sufficient test)
  wide:   RelaySelect.rank true Need J: c H1 is charged 2^34 c + 1 (if Chosen), other Bottom c face, nonBottom <= (2^34+1) kappa c
Reported as exact unions of u-classes (2-adic mass of u), per call and summed.
"""
import sys, os
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pump'))
from walk import cycle_point, centre, H1_FORCED
from price import compose, cellw, kappa, bottom
KAP = [1 if bottom(x) else kappa(x) for x in range(576)]
BOT = [bottom(x) for x in range(576)]

def v2(x):
    return (x & -x).bit_length() - 1

def union_mass(balls):
    """balls: list of (u0, k) = class u0 mod 2^k; nested or disjoint. Exact union mass."""
    strs = sorted(set(format(u0, '0%db' % k)[::-1] if k else '' for u0, k in balls))
    top = None; cnt = {}
    for s in strs:
        if top is not None and s.startswith(top): continue
        top = s; cnt[len(s)] = cnt.get(len(s), 0) + 1
    if not cnt: return Fraction(0)
    K = max(cnt)
    return Fraction(sum(v << (K - k) for k, v in cnt.items()), 1 << K)

def main():
    fam_path, call_path = sys.argv[1], sys.argv[2]
    MMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    cells = []   # (r, n, I, slope, orient, famidx, m, ltype)
    fi = 0
    for l in open(fam_path):
        if l.startswith('#'): continue
        f = l.rstrip('\n').split('\t')
        if f[0] != 'relay' or f[14] != 'yes': continue
        p = tuple(map(int, f[2])) if f[2] != '-' else (); w = tuple(map(int, f[3])); e = tuple(map(int, f[4])) if f[4] != '-' else ()
        orient = int(f[7]); q = H1_FORCED + p
        Cq, Cw, Ce = cellw(q), cellw(w), cellw(e); cur = Cq
        for m in range(MMAX + 1):
            r, a, o, n = compose(cur, Ce)
            # c on the whole cell: orient 0: c = a + 3^o (B - r)/2^n; orient 1: c = (a + 3^o (B - r)/2^n + 1)/9  (integers)
            cells.append((r, n, a, 3 ** o, orient, fi, m, f[11]))
            cur = compose(cur, Cw)
        fi += 1
    calls = []
    for l in open(call_path):
        if l.startswith('page'): continue
        g = l.rstrip('\n').split('\t')
        calls.append((g[0], g[1], int(g[2]), int(g[3]), int(g[7]), int(g[8]), g[6]))
    # index cells by n
    byn = {}
    for c in cells: byn.setdefault(c[1], []).append(c)
    ns = sorted(byn)
    idx_small = {n: {} for n in ns}
    for c in cells: idx_small[c[1]].setdefault(c[0], []).append(c)
    big_cache = {}
    def big_index(a):
        if a not in big_cache:
            d = {}
            for c in cells:
                if c[1] > a: d.setdefault(c[0] & ((1 << a) - 1), []).append(c)
            big_cache[a] = d
        return big_cache[a]
    print('cells (gate-stable families x m<=%d): %d; calls: %d' % (MMAX, len(cells), len(calls)))
    TOT = {k: Fraction(0) for k in ('relay', 'gated', 'face', 'VJ', 'wide', 'direct', 'BgtD', 'BgtD_VJ', 'BgtD_wide', 'h1face')}
    rows = []
    out = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'calls_relay_L22.tsv'), 'w')
    out.write('# page\tgnode\tpos\tD\tB\tB1/D1\tmass_relaycells\tmass_gated\tmass_c<D\tmass_VJpaid\tmass_widepaid\tmass_B<D(direct)\tmass_B>=D_but_VJpaid\n')
    dmods = set()
    for (page, gnode, D0, D1, B0, B1, pos) in calls:
        dmods.add(D0 % 576 if D1 % 576 == 0 else None)
        a = v2(B1); oddB = B1 >> a
        hits = []
        for n in ns:
            if n > a: break
            hits += [(c, 0, 0) for c in idx_small[n].get(B0 & ((1 << n) - 1), [])]
        for c in big_index(a).get(B0 & ((1 << a) - 1), []):
            r, n = c[0], c[1]; k = n - a
            u0 = (((r - B0) >> a) * pow(oddB, -1, 1 << k)) % (1 << k)
            hits.append((c, u0, k))
        balls = {k: [] for k in ('relay', 'gated', 'face', 'VJ', 'wide', 'BgtD_VJ', 'BgtD_wide', 'h1face')}
        for (c, u0, k) in hits:
            r, n, a_, p3, orient, fidx, m, lt = c
            assert (B0 + B1 * u0 - r) % (1 << n) == 0
            balls['relay'].append((u0, k))
            for j in range(64):
                uj, kj = u0 + (j << k), k + 6
                Bv0, Bs = B0 + B1 * uj, B1 << kj          # B = Bv0 + Bs*v, v >= 0
                Dv0, Ds = D0 + D1 * uj, D1 << kj
                c0, cs = a_ + p3 * ((Bv0 - r) >> n), p3 * (Bs >> n)
                if orient == 1:
                    if (c0 + 1) % 9 or cs % 9: continue
                    c0, cs = (c0 + 1) // 9, cs // 9
                if not (c0 % 9 == 1 and cs % 576 == 0): continue      # gate (constant on the sub-class) and class constant
                balls['gated'].append((uj, kj))
                cm = c0 % 576; bot = BOT[cm]; K = KAP[cm]
                lessD = c0 < Dv0 and cs <= Ds and c0 > 0
                if lessD: balls['face'].append((uj, kj))
                vj = c0 > 0 and K * c0 < Dv0 and K * cs <= Ds
                if cm == 82: wpay = (2 ** 34) * c0 + 1 < Dv0 and (2 ** 34) * cs <= Ds
                elif bot: wpay = lessD
                else: wpay = (2 ** 34 + 1) * K * c0 < Dv0 and (2 ** 34 + 1) * K * cs <= Ds
                if vj: balls['VJ'].append((uj, kj))
                if wpay: balls['wide'].append((uj, kj))
                if cm == 82 and lessD: balls['h1face'].append((uj, kj))
                Bge = not (Bv0 < Dv0 and Bs <= Ds)     # direct face purchase fails somewhere on the sub-class
                if Bge and vj: balls['BgtD_VJ'].append((uj, kj))
                if Bge and wpay: balls['BgtD_wide'].append((uj, kj))
        M = {k: union_mass(v) for k, v in balls.items()}
        direct = Fraction(1) if (B0 < D0 and B1 <= D1) else Fraction(0)   # whole call bought at face (every u)
        bgtd = Fraction(1) if B1 > D1 or B0 >= D0 else Fraction(0)
        for k in M: TOT[k] += M[k]
        TOT['direct'] += direct; TOT['BgtD'] += bgtd
        out.write('\t'.join(map(str, [page, gnode, pos, '%d+%du' % (D0, D1), '%d+%du' % (B0, B1), '%.4g' % (B1 / D1)] +
                                ['%.6g' % float(M[k]) for k in ('relay', 'gated', 'face', 'VJ', 'wide')] + ['%.6g' % float(direct), '%.6g' % float(M['BgtD_VJ'])])) + '\n')
        rows.append((page, gnode, pos, D0, D1, B0, B1, M, bgtd))
        if len(rows) % 100 == 0: print('progress', len(rows), flush=True)
    out.close()
    N = len(calls)
    print('D mod 576 (when D1 = 0 mod 576):', sorted(x for x in dmods if x is not None), ' (244/532 = Fixed Bottom: price D in V J and RelaySelect)')
    print('average u-mass per call (exact unions per call, averaged over %d calls):' % N)
    for k, lab in (('relay', 'B in a gate-stable relay cell (m<=%d)' % MMAX), ('gated', '  ... sub-classes with gate c=1 mod 9'),
                   ('face', '  c < D (face)'), ('VJ', '  V J: price(c) < D  [Bottom face; nonBottom kappa*c<D sufficient]'),
                   ('wide', '  RelaySelect wide: price(c) < D'), ('h1face', '  c in H1 and c < D (relay inside H1)'),
                   ('direct', 'B < D for every u (direct face purchase of the whole call)'), ('BgtD', 'calls with B >= D somewhere (B1>D1 or B0>=D0)'),
                   ('BgtD_VJ', 'sub-classes where B >= D but V J relay pays'), ('BgtD_wide', 'sub-classes where B >= D but RelaySelect-wide relay pays')):
        print('  %-75s %.6g' % (lab, float(TOT[k] / N)))
    big = [r for r in rows if r[8]]
    print('calls with B >= D somewhere: %d; with V J relay payment on positive mass: %d' % (len(big), sum(1 for r in big if r[7]['BgtD_VJ'] > 0)))
    for r in sorted(big, key=lambda r: -r[7]['BgtD_VJ'])[:12]:
        print('   %s node %s pos %s: D=%d+%du B=%d+%du (B1/D1=%.3g) relay %.4g, VJ-paid %.4g, wide %.4g' % (
            r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[6] / r[4], float(r[7]['relay']), float(r[7]['BgtD_VJ']), float(r[7]['BgtD_wide'])))

if __name__ == '__main__':
    main()
