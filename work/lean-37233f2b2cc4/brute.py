"""Brute force for lean-37233f2b2cc4: 24|u| < 19*2^P (P>=5) over dev ranges.
End-bound ratio  max(U, L) / (2^P |N|)  with N = 3^a 2^q - 3^b 2^p,
U = Dmax 2^p - Bmin 2^q, L = Bmax 2^q - Dmin 2^p; plus exact integer solutions u."""
from fractions import Fraction as F
import sys

PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
DMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 12
worst = (F(0), None)
worst_int = (F(0), None)
for p in range(0, PMAX + 1):
    for q in range(0, PMAX + 1):
        P = max(p, q)
        if P < 5:
            continue
        for d1 in range(p + 1):
            Bmin, Bmax = -(2**d1), 2**(p - d1) * (3**d1 - 2**d1) - 3**d1
            for b in range(q + 1):
                Dmin, Dmax = -(2**b), 2**(q - b) * (3**b - 2**b) - 3**b
                for de in range(1, DMAX + 1):
                    a = d1 + de
                    if (a, p) == (b, q):
                        continue
                    N = 3**a * 2**q - 3**b * 2**p
                    if N == 0:
                        continue
                    U = Dmax * 2**p - Bmin * 2**q
                    L = Bmax * 2**q - Dmin * 2**p
                    r = F(max(U, L), 2**P * abs(N)) * 24 / 19
                    if r > worst[0]:
                        worst = (r, (p, q, d1, b, de, U >= L))
                    # integer extremal solutions: u = (D 2^p - B 2^q)/N, choose u extreme
                    # cheap: only check when ratio >= 1
                    if r >= 1:
                        print("END-BOUND FAILS", p, q, d1, b, de, r)
print("worst end ratio (24*end)/(19*2^P|N|):", worst[0], float(worst[0]), worst[1])
