#!/usr/bin/env python3
"""mixed.py -- mixed-radix refinement of open V J classes (face-price grammar, work/vjmap/engine.py).

A class B = A + S z (z >= 0) is split into z = rho + R z' (R = 3^k, or R = 2^t for the dyadic control); each
sub-class B' = (A + S rho) + (R S) z' is solved by engine.solve (helpers = all Bottom forms c0 + c1 z' with
0 < c0 < A + S rho, c1 <= R S).  Because the grammar enumerates every Bottom helper below the buyer, a shape-
restricted pool cannot close more than this; the only new freedom is the radix of the class.
Per sub-class we record: upper contacts (at norm(9B'-1)), lower contacts, status; and for each new upper contact
the excess of odd steps u - o1 (u = odd steps of the helper branch up to the label, o1 = odd steps of the arm),
which is > 0 only for helpers that need the 3-adic refinement (Paper: in a dyadic class u <= o1 on the 9c-1
branch and u <= o1 + 2 on the c branch).
Usage: python3 -I mixed.py IN.tsv OUT.tsv KMAX TDYAD [M]
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe
engine = probe.engine

def odd_steps(form, L):
    u = 0; f = form
    while f != L:
        if f[0] % 2: u += 1
        f = probe.T(f)
    return u

def analyse(A, S, M):
    ob0, ob1 = probe.orbit((A, S)), probe.orbit((9*A - 1, 9*S))
    L0, L1 = ob0[-1], ob1[-1]
    o1 = sum(1 for f in ob1[:-1] if f[0] % 2)
    cu = probe.contacts(L1, A, S); cl = probe.contacts(L0, A, S)
    exc = [(br, odd_steps(form, L1) - o1) for br, c0, c1, j, form in cu]
    st = engine.solve(A, S, M)[0]
    return len(cu), len(cl), st, exc

def main():
    fin, fout, KMAX, TD = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    M = int(sys.argv[5]) if len(sys.argv) > 5 else 150
    out = open(fout, 'w')
    out.write('# row\tdepth\tres\tradix\tsubclasses\tsub_up>0\tsub_low>0\tsub_closed\tall_closed\tstatuses\tup_excess(branch:u-o1)\n')
    for line in open(fin):
        if line.startswith('#') or not line.strip(): continue
        row, A0, S0, d, r = line.split()[:5]
        A0, S0, d, r = int(A0), int(S0), int(d), int(r)
        A, S = A0 + S0*r, S0 << d
        radices = [('1', 1)] + [('3^%d' % k, 3**k) for k in range(1, KMAX + 1)] + [('2^%d' % t, 2**t) for t in range(1, TD + 1)]
        for nm, R in radices:
            res = [analyse(A + S*rho, R*S, M) for rho in range(R)]
            nup = sum(1 for x in res if x[0]); nlo = sum(1 for x in res if x[1])
            ncl = sum(1 for x in res if not x[2].startswith('open'))
            sts = ','.join(sorted(set(x[2] for x in res)))
            exc = ' '.join('%s:%d' % e for x in res for e in x[3])
            out.write('%s\t%d\t%d\t%s\t%d\t%d\t%d\t%d\t%d\t%s\t%s\n' % (row, d, r, nm, R, nup, nlo, ncl, int(ncl == R), sts, exc))
            out.flush()

if __name__ == '__main__':
    main()
