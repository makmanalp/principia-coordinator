#!/usr/bin/env python3
"""Ternary splitting at a 2-adic address.  Row B = A0 + S0 n; the dyadic class n = n* mod 2^d around the address
n* (a rational, odd denominator) is split into the 3^k classes n = rho mod 3^k; each mixed class
B = (A0 + S0 n_c) + S0 2^d 3^k t is solved by the reference engine (vj list: grammar G0 + interval flags).
A mixed class that is closed is closed for every member, whatever its 2-adic distance to the address.
Usage: python3 -I ternary.py A0 S0 NUM/DEN KMAX M d1 d2 ...   (NUM/DEN = n*, or an integer residue for a control)
"""
import sys, subprocess, collections
from fractions import Fraction as F
A0, S0 = int(sys.argv[1]), int(sys.argv[2]); nstar = F(sys.argv[3]); KMAX, M = int(sys.argv[4]), int(sys.argv[5])
ds = [int(x) for x in sys.argv[6:]]
print('# k\td\tclasses\tG0_closed\tupper_settled\tlower_settled\tG1_closed\tupper_bare\tboth_bare')
for d in ds:
    for k in range(KMAX + 1):
        q = 3**k; cnt = collections.Counter()
        for rho in range(q):
            # n = rho + q m, m = (n* - rho)/q mod 2^d
            m = (nstar - rho)/q
            r = m.numerator * pow(m.denominator, -1, 1 << d) % (1 << d)
            out = subprocess.run(['./vj', 'list', str(A0 + S0*rho), str(S0*q), str(M)], input='%d %d\n' % (d, r),
                                 capture_output=True, text=True).stdout.split('\t')
            st, fl = out[2], int(out[3])
            closed = not st.startswith('open')
            cnt['g0'] += closed; cnt['up'] += bool(fl & 2); cnt['lo'] += bool(fl & 1)
            cnt['g1'] += closed or (fl & 3) == 3; cnt['ub'] += bool(fl & 8) and not closed; cnt['bb'] += (fl & 12) == 12 and not closed
        print('%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d' % (k, d, q, cnt['g0'], cnt['up'], cnt['lo'], cnt['g1'], cnt['ub'], cnt['bb']), flush=True)
