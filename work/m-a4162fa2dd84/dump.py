import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "row314-low"))
import lib314 as Lb
from fractions import Fraction as F
a, Vlo, Vhi, cap = map(int, sys.argv[1:5])
Gam = (a+3)//2; r81 = Lb.r81_of(a)
for V in range(Vlo, Vhi+1):
    mod2 = 1 << (V+1); nu = (-pow(3**Gam, -1, mod2)) % mod2
    x = (nu + (1 << V)) % mod2
    r = next(x + mod2*t for t in range(81) if (x + mod2*t) % 81 == r81)
    for rr in (r, r + 162*(1 << V)):
        w = (3**Gam*rr + 1) >> V
        far = (w + pow(3, -V, 4)) % 4 != 0
        ch, n = Lb.close(a, rr, V+1, cap)
        L, U, B0, A = Lb.roots(a, rr, V+1)
        print(f"V={V} far={far} w0={w} w%4={w%4} A={A} L={L} U={U} nodes={n}")
        if ch:
            for (al, aa, b) in ch:
                row = {244:'224',82:'314'}.get(al%288, '303' if al%144==91 else '?')
                # express alpha as affine in w0: alpha = (p*2^V*w0 + q)/3^k guess
                print(f"    row{row} alpha={al} a-V={aa-V} b={b} alpha/B0={al/B0:.4f} slope/S={F((1<<aa)*3**b, 9<<A)}")
