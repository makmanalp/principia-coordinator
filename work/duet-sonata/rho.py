# Control for the boundary picture (own code, Sonata).
# qx+1 with T(x)=x/2 or (qx+1)/2.  T^n(x) = (q^L x + N_n)/2^n = (q^L/2^n)(x - rho_n),  rho_n = -N_n/q^L.
# q=5: rho_n converges in R (reflected walk contracts at the real place). Claim tested:
#   x and x+1 merge (T^n x = T^n (x+1) for large n)  <=>  rho(x+1) - rho(x) = 1 exactly at depth n.
# q=3: rho_n diverges (|rho_n| -> infinity), no real boundary coordinate.
import random, sys
from fractions import Fraction
def run(q, K, S, seed=5):
    rnd = random.Random(seed); B = 3*K + 100
    merged = 0; agree = 0; deltas = []; growth = []
    for _ in range(S):
        x = rnd.getrandbits(B) | (1 << B)
        res = []
        for x0 in (x, x+1):
            y = x0; L = 0; N = 0   # T^n(x0) = (q^L x0 + N)/2^n
            for n in range(K):
                if y & 1: y = (q*y+1) >> 1; N = q*N + (1 << n); L += 1
                else: y >>= 1
            res.append((y, L, N))
        (y1, L1, N1), (y2, L2, N2) = res
        m = (y1 == y2)
        d = Fraction(-N2, q**L2) - Fraction(-N1, q**L1) - 1   # rho_K(x+1) - rho_K(x) - 1
        merged += m; agree += (m == (d == 0))
        deltas.append(float(d)); growth.append(float(Fraction(N1, q**L1)))
    deltas.sort(key=abs)
    print("q=%d K=%d samples=%d merged=%d (%.4f)  [merged <=> delta==0] holds in %d/%d" % (q, K, S, merged, merged/S, agree, S))
    nz = [abs(v) for v in deltas if v != 0]
    print("   smallest nonzero |delta|: %.3e   median |delta|: %.3e   median |rho_K(x)|: %.3e" % (nz[0], nz[len(nz)//2], sorted(growth)[S//2]))
run(5, 200, 4000); run(5, 400, 4000); run(3, 200, 2000); run(3, 400, 2000)
