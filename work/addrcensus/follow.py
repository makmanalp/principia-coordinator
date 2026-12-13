#!/usr/bin/env python3
"""Follow single 2-adic addresses down the forest: for an address B* = a/b on a row B = A0 + S0 n, the class of
depth d containing it is n = z* mod 2^d, z* = (B* - A0)/S0 in Z_2.  Each class is solved by the reference engine
(vj list; grammar G0 + interval flags).  Reports the first depth at which the class is closed, or 'open to DMAX'.
Usage: python3 -I follow.py A0 S0 DMIN DMAX M  < lines "a/b [tag]"
"""
import sys, subprocess
from fractions import Fraction as F
A0, S0, DMIN, DMAX, M = (int(x) for x in sys.argv[1:6])
def T(x): return x/2 if x.numerator % 2 == 0 else (3*x + 1)/2
for line in sys.stdin:
    if not line.strip() or line.startswith('#'): continue
    tok = line.split(); B = F(tok[0]); tag = ' '.join(tok[1:])
    z = (B - A0)/S0
    assert z.denominator % 2 == 1, 'address not on this row'
    res = []
    inp = ''
    for d in range(DMIN, DMAX + 1):
        r = z.numerator * pow(z.denominator, -1, 1 << d) % (1 << d); inp += '%d %d\n' % (d, r)
    out = subprocess.run(['./vj', 'list', str(A0), str(S0), str(M)], input=inp, capture_output=True, text=True).stdout
    first = None; g1 = None; trace = []
    for l in out.splitlines():
        d, r, st, fl = l.split('\t'); d = int(d); fl = int(fl)
        trace.append('%d:%s/%d' % (d, st[0] if not st.startswith('open') else ('o' if st == 'open-exhausted' else 'O'), fl))
        if first is None and not st.startswith('open'): first = (d, st)
        if g1 is None and (fl & 3) == 3: g1 = d
    print('%s\t%s\tG0:%s\tG1:%s\t%s' % (tok[0], tag, 'closed at %d (%s)' % first if first else 'open to %d' % DMAX,
          'interval at %d' % g1 if g1 is not None else ('same as G0' if first else 'open to %d' % DMAX), ' '.join(trace)), flush=True)
