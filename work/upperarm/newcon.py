#!/usr/bin/env python3
"""New upper contacts created by ternary splitting.  For a class B = A + S z and z = rho + 3^k z', list the
contacts at the upper label of each sub-class (probe.contacts, complete) and classify each one:
  inherited  : the restriction of a contact of the dyadic class (always present: Paper, see NOTE.md);
  late-cheap : c1'/3^k = c1 integral, c0 = c0' - c1 rho >= A: a form of the dyadic class that is below B only
               for z >= rho (fails Less at z = 0);
  deep-3     : 3^k does not divide c1': the helper is not a form on the dyadic class (needs the 3-adic residue).
Usage: python3 -I newcon.py IN.tsv KMAX > out.tsv"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe
fin, KMAX = sys.argv[1], int(sys.argv[2])
print('# row\tdepth\tres\tk\tsubclasses\tinherited\tlate_cheap\tdeep3\tsub_with_new')
for line in open(fin):
    if line.startswith('#') or not line.strip(): continue
    row, A0, S0, d, r = line.split()[:5]; A0, S0, d, r = int(A0), int(S0), int(d), int(r)
    A, S = A0 + S0*r, S0 << d
    base = set((c0, c1, br) for br, c0, c1, j, f in probe.contacts(probe.orbit((9*A - 1, 9*S))[-1], A, S))
    for k in range(1, KMAX + 1):
        R = 3**k; inh = lc = d3 = sw = 0
        for rho in range(R):
            A2, S2 = A + S*rho, R*S
            L1 = probe.orbit((9*A2 - 1, 9*S2))[-1]
            new = 0
            for br, c0, c1, j, f in probe.contacts(L1, A2, S2):
                if c1 % R == 0 and (c0 - (c1//R)*rho, c1//R, br) in base: inh += 1
                elif c1 % R == 0: lc += 1; new = 1
                else: d3 += 1; new = 1
            sw += new
        print('%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d' % (row, d, r, k, R, inh, lc, d3, sw), flush=True)
