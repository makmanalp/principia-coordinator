#!/usr/bin/env python3
"""Follow the nested dyadic classes around the 2-adic point where the lower root y hits a given
rational value.  For height J the arms of B after J+2 steps are y = T^(J+2)(20) + 3^oL n and
y' = T^(J+2)(179) + 3^(oU+2) n.   usage: path.py J ynum yden VMIN VMAX [cap]"""
import sys, importlib.util
from fractions import Fraction
spec = importlib.util.spec_from_file_location("tree", __file__.replace("path.py", "treelib.py"))
T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
J = int(sys.argv[1]); y = Fraction(int(sys.argv[2]), int(sys.argv[3])); V0 = int(sys.argv[4]); V1 = int(sys.argv[5])
cap = int(sys.argv[6]) if len(sys.argv) > 6 else 2000
cL, oL = T.run(20, J+2); cU, oU = T.run(179, J+2)
nstar = (y - cL) / 3**oL
print("lower root after J+2 steps:", cL, "+ 3^%d n" % oL, "; upper:", cU, "+ 3^%d n" % (oU+2), "; n* =", nstar, " y' =", cU + 3**(oU+2)*nstar)
r9 = [r for r in range(9) if (pow(2, J, 9) * r) % 9 == 2][0]
for V in range(V0, V1+1):
    M2 = 1 << (V+1)
    r2 = nstar.numerator * pow(nstar.denominator, -1, M2) % M2
    # CRT with mod 9
    r = (r2 + M2 * ((r9 - r2) * pow(M2, -1, 9) % 9)) % (9*M2)
    ch, n, info = T.close(J, r, V, cap, True)
    print(f"V={V} r={r} t={r/(9*M2):.3f} ->", "CLOSED len %d" % len(ch) if ch is not None else ("EXHAUSTED" if n < 0 else "CAP"), "roots", abs(n), info, flush=True)
