#!/usr/bin/env python3
"""Partial re-check of anton's k = 16 data (chat 16c32942): ray membership and the two Foot congruences.  Dingus30, stdlib.
Usage: python3 -I k16check.py LEAN_DIR.  Not re-checked here: the primitive-form / packet-graph part of the Mark filter."""
import sys, os, re
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'shield-rays'))
from common import *
D = sys.argv[1]; RHO = 10224495779
def gates(globpat):
    books = {}
    for path in sorted(Path(D).glob(globpat)):
        for k, rhs in re.findall(r'def (\w+) : List Gate := \[([^\n]+)', path.read_text()):
            books[k] = [(int(a), int(s)) for a, s, c, b in re.findall(GATE, rhs)]
    return books
foot = gates('Row314FootData[0-9]*.lean')
for k, bc, bs, oc, os_ in ((16, 2220226801426, 2229025112064, 285522994, 286654464),):
    u0 = (bc - 82) // 576
    print('k=%d: B = %d + %s t; (B-82)%%576 = %d; u - (rho + 2^(k-1)) mod 2^k = %d; slope/576 mod 2^k = %d'
          % (k, bc, fac(bs), (bc - 82) % 576, (u0 - RHO - 2**(k - 1)) % 2**k, (bs // 576) % 2**k))
    print('   owner = %d + %s t ; owner mod 8*... : owner %% 576 = %d' % (oc, fac(os_), oc % 576))
    hits = []
    for b, gl in foot.items():
        for gi, (a, s) in enumerate(gl):
            g = gcd(s, os_)
            if (a - oc) % g: continue
            m = s // g; t0 = ((a - oc) // g * pow(os_ // g, -1, m)) % m if m > 1 else 0
            hits.append((b, gi, t0, m, a, s))
    print('   Foot gates met modularly by the owner ray (no lower cutoff): %d' % len(hits))
    for h in hits: print('     %s[%d]: t = %d mod %s   (gate %d + %s v)' % (h[0], h[1], h[2], fac(h[3]), h[4], fac(h[5])))
