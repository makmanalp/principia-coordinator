#!/usr/bin/env python3
"""probe.py -- which Bottom helpers touch the arms of a V J class (face-price grammar of work/vjmap/engine.py).

For a class B = A + S z (row A0 + S0 n, n = r mod 2^d, so A = A0 + S0 r, S = S0 2^d) the arms are
L0 = norm(B) (lower) and L1 = norm(9B-1) (upper).  A *contact* of an arm is a helper edge at its label: a Bottom
form c = c0 + c1 z with 0 < c0 < A, c1 <= S (WalletBottomFork.Less) such that norm(c) = L (branch 'c') or
norm(9c-1) = L (branch '9c-1').  The backward enumeration from L is complete (engine.back), so the contact list
is exact for this grammar: an empty list at L1 is the census flag 'upper bare' (for classes whose upper component
is {L1}).

Per contact we record: slope c1 = 2^a 3^b, offset c0, Bottom profile, j = forced steps from the branch form to L,
meet = first step i of the arm's own forced orbit (0..K) whose form the branch's orbit hits, the other end of the
edge (is it L0 / L1 itself), and the centring of c on each arm in the sense of n-4ce0013262:
X*(h,dd) = c1 (a_h - dd)/s_h, dd in {0, 1, -1, -5, -17}; delta = (c0 - X*)/M with M = 288 (144 for 91 mod 144);
centred iff |delta| <= 1/2 for some dd.

For classes that are paid we also rerun engine.solve (M labels per side) and record the hop of the paid path that
ends on the upper side.

Usage: python3 -I probe.py IN.tsv OUT_contacts.tsv OUT_classes.tsv [M]
  IN.tsv lines: row A0 S0 depth residue census_status
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'vjmap'))
import engine                                     # our own engine (work/vjmap/engine.py), unchanged
from fractions import Fraction as F

DD = (0, 1, -1, -5, -17)

def T(f):
    a, s = f
    if a % 2: return ((3*a + 1)//2, 3*s//2)
    return (a//2, s//2)

def orbit(f):
    """forced forms of f until the slope is odd (inclusive)."""
    out = [f]
    while f[1] % 2 == 0:
        f = T(f); out.append(f)
    return out

def back_j(X, smax):
    stack = [(X[0], X[1], 0)]
    while stack:
        a, s, j = stack.pop()
        yield a, s, j
        if engine.least(2*s) <= smax: stack.append((2*a, 2*s, j + 1))
        if s % 3 == 0 and (2*a - 1) % 3 == 0:
            b = (2*a - 1)//3
            if b % 2 and engine.least(2*s//3) <= smax: stack.append((b, 2*s//3, j + 1))

def profile(c0, c1):
    if c1 % 144 == 0 and c0 % 144 == 91: return '91/144'
    if c0 % 288 == 244: return '244/288'
    if c0 % 288 == 82:
        if c1 % 576 == 0: return '82/576' if c0 % 576 == 82 else '370/576'
        return '82/288'
    return '?'

def v(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k, n

def centring(c0, c1, L):
    a, s = L; M = 144 if profile(c0, c1) == '91/144' else 288
    best = None
    for dd in DD:
        x = F(c1*(a - dd), s); dl = (F(c0) - x)/M
        if best is None or abs(dl) < abs(best[0]): best = (dl, dd)
    return best

def contacts(L, A, S):
    out = []
    for a, s, j in back_j(L, 9*S):
        if j and s <= S and 0 < a < A and engine.bottom(a, s):
            out.append(('c', a, s, j, (a, s)))
        if j and (a + 1) % 9 == 0 and s % 9 == 0:
            c0, c1 = (a + 1)//9, s//9
            if 0 < c0 < A and c1 <= S and engine.bottom(c0, c1):
                out.append(('9c-1', c0, c1, j, (a, s)))
    return out

def meet(branch_form, arm_orbit):
    idx = {f: i for i, f in enumerate(arm_orbit)}
    for t, f in enumerate(orbit(branch_form)):
        if f in idx: return idx[f], t
    return None, None

def main():
    fin, fc, fk = sys.argv[1], sys.argv[2], sys.argv[3]
    M = int(sys.argv[4]) if len(sys.argv) > 4 else 150
    oc = open(fc, 'w'); ok = open(fk, 'w')
    oc.write('# row\tdepth\tres\tstatus\tarm\tbranch\tc0\tc1\ta\tb\tprofile\tj\tmeet\tK\tother\tdelta_up\tdd_up\tcent_up\tdelta_low\tdd_low\tcent_low\n')
    ok.write('# row\tdepth\tres\tstatus\tK0\tK1\tn_up\tn_low\tn_up_cent\tn_low_cent\tsolve\tpath_hops\tlast_hop\tlast_hop_profile\tlast_hop_slope\n')
    for line in open(fin):
        if line.startswith('#') or not line.strip(): continue
        row, A0, S0, d, r, st = line.split()[:6]
        A0, S0, d, r = int(A0), int(S0), int(d), int(r)
        A, S = A0 + S0*r, S0 << d
        ob = [orbit((A, S)), orbit((9*A - 1, 9*S))]
        L = [ob[0][-1], ob[1][-1]]
        n = {}; ncent = {}
        for arm in (0, 1):
            cl = contacts(L[arm], A, S); n[arm] = len(cl); ncent[arm] = 0
            for br, c0, c1, j, form in cl:
                ka, rest = v(c1, 2); kb, rest = v(rest, 3); assert rest == 1
                mi, _ = meet(form, ob[arm])
                other = engine.norm(9*c0 - 1, 9*c1)[0] if br == 'c' else engine.norm(c0, c1)[0]
                oth = 'L0' if other == L[0] else ('L1' if other == L[1] else '-')
                du, ddu = centring(c0, c1, L[1]); dl, ddl = centring(c0, c1, L[0])
                cu = int(abs(du) <= F(1, 2)); clo = int(abs(dl) <= F(1, 2))
                if (cu if arm == 1 else clo): ncent[arm] += 1
                oc.write('%s\t%d\t%d\t%s\t%s\t%s\t%d\t%d\t%d\t%d\t%s\t%d\t%s\t%d\t%s\t%.4f\t%d\t%d\t%.4f\t%d\t%d\n' % (
                    row, d, r, st, 'up' if arm else 'low', br, c0, c1, ka, kb, profile(c0, c1), j, mi, len(ob[arm]) - 1,
                    oth, float(du), ddu, cu, float(dl), ddl, clo))
        if st in ('open', 'fork') and os.environ.get('SOLVE_ALL') != '1': sv, ev = st + '(census)', ''
        else: sv, ev, stt = engine.solve(A, S, M)
        hops = ev.split() if sv == 'paid' else []
        last = hops[-1] if hops else ''
        lp = ls = ''
        if last:
            c0s, rest = last.split('+'); c1s = rest.split('z')[0]
            lp = profile(int(c0s), int(c1s)); ka, rr = v(int(c1s), 2); kb, rr = v(rr, 3); ls = '2^%d3^%d' % (ka, kb)
        ok.write('%s\t%d\t%d\t%s\t%d\t%d\t%d\t%d\t%d\t%d\t%s\t%d\t%s\t%s\t%s\n' % (row, d, r, st, len(ob[0]) - 1, len(ob[1]) - 1,
                 n[1], n[0], ncent[1], ncent[0], sv, len(hops), last, lp, ls))
        oc.flush(); ok.flush()

if __name__ == '__main__':
    main()
