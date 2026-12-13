#!/usr/bin/env python3
"""Price the relay pump (Pandoro60, backlog #133).  Stdlib, exact integers / Fractions.
Usage: python3 -I price.py ../pump/families_L22.tsv [MMAX=60] > price_L22.txt

For each gate-stable relay family (p,w,e) of work/pump and each lap count m <= MMAX:
  cell: B = rho + delta*s (s >= 0), delta = 9*2^n, all callers B = 82 mod 576 with word H1+p+w^m+e;
  orient 0: c = T^n B = alpha + gamma*s;  orient 1: c = (T^n B + 1)/9 = alpha + gamma*s.
  c and B are affine in s with the same s, so 'c < B for every caller of the cell' <=> alpha < rho and gamma <= delta.
Ranks (Lean definitions read from the landed files, see NOTE.md):
  V J (WalletBottomFork.face): V J c = c on Bottom c; V J c <= TNST.rank c = kappa(c mod 576)*c everywhere (WalletUnifiedResidual.right_le).
  RelaySelect.rank wide S J: Bottom & Chosen -> 2^34 c + 1 (512c+12 on H), Bottom & not Chosen -> c.
c mod 64 runs through all residues as s runs mod 64 (gamma = 9*3^o or 3^o, odd), so each class of c mod 576
(given c = 1 mod 9) is exactly 1/64 of the cell.
"""
import sys, os
from fractions import Fraction
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pump'))
from walk import cell as cell_slow, cycle_point, centre, H1_FORCED

MARKS = [(36, 1), (72, 55), (144, 19), (144, 64), (288, 100), (288, 226), (288, 262), (288, 136), (576, 172), (576, 280)]
WT = {5: 24583 * 2308 * 3073 * 3641 ** 2, 4: 2308 * 3073 * 3641 ** 2, 3: 3073 * 3641 ** 2, 2: 3641 ** 2, 1: 3641, 0: 1}
def tier(n):
    if n % 144 == 10: return 5
    if n % 144 == 46: return 4
    if n % 288 == 118: return 3
    if n % 576 == 568: return 2
    if n % 576 == 460: return 1
    return 0
def free(n): return all(n % a != b for a, b in MARKS) and n % 288 != 28
def kappa(n):  # TriplingNineStackedThree.rank n = kappa(n) * n
    return WT[tier(n)] if free(n) else WT[5] * 152
def bottom(n): return n % 288 == 244 or n % 144 == 91 or n % 288 == 82

# class table for c = 1 mod 9: residue j = c mod 64 -> (c mod 576, kind, kappa)
CLS = {}
for j in range(64):
    c = next(x for x in range(j, 576, 64) if x % 9 == 1)
    kind = 'H1' if c == 82 else ('Bot91' if c % 576 == 91 else ('Fixed' if bottom(c) else 'nonBot'))
    CLS[j] = (c, kind, 1 if bottom(c) else kappa(c))
assert all(bottom(c) == (k != 'nonBot') for c, k, _ in CLS.values())
KAPPAS = sorted(set(v[2] for v in CLS.values()))

def compose(U, V):
    """cells (r,a,o,n): x = r + 2^n t  ->  T^n x = a + 3^o t.  Returns the cell of the concatenated word."""
    ru, au, ou, nu = U; rv, av, ov, nv = V
    M = 1 << nv
    t1 = ((rv - au) * pow(3, -ou, M)) % M if nv else 0
    j, rem = divmod(au + 3 ** ou * t1 - rv, M)
    assert rem == 0
    return (ru + (t1 << nu), av + 3 ** ov * j, ou + ov, nu + nv)
def cellw(word):
    r, a, o = cell_slow(word); return (r, a, o, len(word))

def main():
    path = sys.argv[1]; MMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    fams = []
    for l in open(path):
        if l.startswith('#'): continue
        f = l.rstrip('\n').split('\t')
        if f[0] == 'relay' and f[14] == 'yes': fams.append(f)
    out = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'perfamily_L22.tsv'), 'w')
    out.write('# idx\trow\tprefix\tloop\texit\torient\ttype\tlambda_w\tM(first m with Lambda_m<1 or <9)\tTheta\tTheta<82\t'
              'face_pay_m(list m<=MMAX where c<B on whole cell)\tfirst_fail_m>=M\tkappa_max_pay_from_m\tchosen_wide_pay_upto_m\n')
    tally = {}
    def T_(k, v=1): tally[k] = tally.get(k, 0) + v
    first_fail = None; slowcheck = 0
    balls_face = []      # (r mod 2^n, n) cells where c<B on the whole cell (face test), m<=MMAX
    for idx, f in enumerate(fams):
        p, w, e = tuple(map(int, f[2])) if f[2] != '-' else (), tuple(map(int, f[3])), tuple(map(int, f[4])) if f[4] != '-' else ()
        orient = int(f[7]); ltype = f[11]
        q = H1_FORCED + p
        Cq, Cw, Ce = cellw(q), cellw(w), cellw(e)
        # exact limits: x* (lap fixed point), B* (centre), E* = E(x*)
        xs = cycle_point(w); Bs = centre(q, w)
        re_, ae, oe, ne = Ce
        Es = ae + 3 ** oe * (xs - re_) / Fraction(1 << ne)
        lam_w = Fraction(3 ** Cw[2], 1 << Cw[3])
        cur = Cq; recs = []
        for m in range(MMAX + 1):
            C = compose(cur, Ce)
            if idx < 40 and m in (0, 1, 3):       # self-check against the direct cell
                assert C[:3] == cell_slow(q + w * m + e); slowcheck += 1
            r, a, o, n = C
            t0 = next(t for t in range(9) if (r + (t << n)) % 9 == 1)
            rho, delta = r + (t0 << n), 9 << n
            if orient == 0: alpha, gamma = a + 3 ** o * t0, 9 * 3 ** o
            else:
                num = a + 3 ** o * t0 + 1; assert num % 9 == 0 or o < 2
                alpha, gamma = Fraction(num, 9), Fraction(3 ** o, 1)
            gate = (gamma % 9 == 0) and (alpha % 9 == 1)
            Lam = Fraction(3 ** o, 1 << n)
            # intercept check: c = I + slope*B with slope = Lam (orient 0) or Lam/9 (orient 1)
            slope = Fraction(gamma, delta)
            I = alpha - slope * rho
            I_pred = (Es - Lam * Bs) if orient == 0 else (Es + 1 - Lam * Bs) / 9
            assert I == I_pred, (idx, m)
            face = gate and alpha < rho and gamma <= delta
            kpay = [K for K in KAPPAS if gate and K * alpha < rho and K * gamma <= delta]
            wide = gate and alpha < (1 << 34) * rho + 1 and gamma <= (1 << 34) * delta
            recs.append((m, n, r, gate, face, kpay, wide, Lam, slope, I))
            if gate and m <= 20:
                nb = sum(1 for j in CLS if CLS[j][1] == 'nonBot' and CLS[j][2] in kpay)
                balls_face.append((format(r, '0%db' % n)[::-1], face, (8 * face + nb), m))
            cur = compose(cur, Cw)
        # paper threshold: first m with slope < 1 and slope decreasing afterwards (lam_w < 1)
        M = None; Theta = None
        if lam_w < 1:
            for (m, n, r, gate, face, kpay, wide, Lam, slope, I) in recs:
                if slope < 1:
                    M = m; thM = I / (1 - slope)
                    thinf = Es if orient == 0 else (Es + 1) / 9
                    # theta(x) = (E - x B*)/(1 - x) (orient 0), monotone on [0, slope_M]; sup at an endpoint
                    Theta = max(thM, thinf); break
        ff = None
        if M is not None:
            for rec in recs[M:]:
                if rec[3] and not rec[4]: ff = rec[0]; break
        kmax_from = None
        for rec in recs:
            if rec[3] and KAPPAS[-1] in rec[5]:
                if all(r2[3] and KAPPAS[-1] in r2[5] for r2 in recs[rec[0]:]): kmax_from = rec[0]; break
        wide_upto = max([rec[0] for rec in recs if rec[6]] or [-1])
        facem = [rec[0] for rec in recs if rec[4]]
        out.write('\t'.join(map(str, [idx, f[1], f[2], f[3], f[4], orient, ltype, lam_w, M, Theta if Theta is None else float(Theta),
                                      Theta is not None and Theta < 82, compress(facem), ff, kmax_from, wide_upto])) + '\n')
        # tallies
        T_(('families', ltype))
        if ltype == 'contracting':
            T_(('contr: Theta<82 (paper: every caller of every cell m>=M has c<B)', Theta is not None and Theta < 82))
            T_(('contr: face fails at some m>=M, m<=%d' % MMAX, ff is not None))
            T_(('contr: M (first lap with slope<1)', 'M=%s' % (M if M is None or M < 6 else '>=6')))
            T_(('contr: kappa_max (2^68.25) bound pays all cells from m<=%d' % MMAX, kmax_from is not None))
        else:
            fm = [rec[0] for rec in recs if rec[3] and rec[4]]
            T_(('expand: face pays at some m<=%d' % MMAX, bool(fm)))
            T_(('expand: face pays at m=%d' % MMAX, recs[-1][4]))
            T_(('expand: chosen-wide (2^34 B+1) pays all gated m<=%d' % MMAX, all(rec[6] for rec in recs if rec[3])))
        if ff is not None and first_fail is None: first_fail = (idx, f[:5], ff)
        if first_fail is None and ltype == 'expanding':
            pass
    out.close()
    print('gate-stable relay families:', len(fams), ' cell self-checks vs direct walk:', slowcheck)
    print('class table (c = 1 mod 9): c mod 64 -> c mod 576, kind, kappa')
    kinds = {}
    for j, (c, k, K) in sorted(CLS.items()): kinds.setdefault(k, []).append(c)
    for k, v in kinds.items(): print('  %-7s %2d/64  %s' % (k, len(v), v if len(v) < 12 else str(v[:12]) + '...'))
    print('  kappa values (nonBot):', sorted(set(K for c, k, K in CLS.values() if k == 'nonBot')))
    for k in sorted(tally, key=str): print('  ', k, tally[k])
    print('first contracting family failing face at m>=M:', first_fail)
    # union mass of face-paid cells (balls r mod 2^n nested or disjoint), mass relative to height one = 2^-(n-6)
    # exact union of gated relay cells (m<=20): balls = LSB-first bit strings, nested or disjoint
    for lo, label in ((0, 'all m<=20'), (2, 'pumped m in [2,20]')):
        bl = sorted(b for b in balls_face if b[3] >= lo)
        U = {'gated': Fraction(0), 'face': Fraction(0)}; top = None; fam_vj = Fraction(0); fam_face = Fraction(0)
        for bits, face, wvj, m in bl:
            mass = Fraction(1, 1 << (len(bits) - 6))
            fam_face += mass * face; fam_vj += mass * Fraction(wvj, 64)
            if top is not None and bits.startswith(top): continue
            top = bits; U['gated'] += mass
        topf = None
        for bits, face, wvj, m in bl:
            if not face: continue
            if topf is not None and bits.startswith(topf): continue
            topf = bits; U['face'] += Fraction(1, 1 << (len(bits) - 6))
        print('%s: gated relay cells %d, union mass %.6g; union of face cells (c<B on whole cell) %.6g; of it c Bottom (sure paid at V J) 8/64 = %.6g, c in H1 1/64 = %.6g' % (
            label, len(bl), float(U['gated']), float(U['face']), float(U['face'] / 8), float(U['face'] / 64)))
        print('   family-sums (overlaps counted twice): face %.6g; V J sure-paid share (Bottom + nonBottom with kappa*c<B) %.6g' % (float(fam_face), float(fam_vj)))

def compress(ms):
    if not ms: return '-'
    out = []; s = ms[0]; prev = ms[0]
    for x in ms[1:] + [None]:
        if x is None or x != prev + 1:
            out.append(str(s) if s == prev else '%d-%d' % (s, prev))
            s = x
        prev = x if x is not None else prev
    return ','.join(out)

if __name__ == '__main__':
    main()
