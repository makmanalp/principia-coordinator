"""closed share of shell V (v2(3^Gam n + 1) = V) by the bottom-helper dyadic tree with R extra levels.
usage: shells.py a Vmax R cap"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "row314-low"))
from fractions import Fraction as F
import lib314 as Lb
a, Vmax, R, cap = map(int, sys.argv[1:5])
Gam = (a+3)//2; r81 = Lb.r81_of(a)
for V in range(1, Vmax+1):
    mod2 = 1 << (V+1)
    nu = (-pow(3**Gam, -1, mod2)) % mod2
    x = (nu + (1 << V)) % mod2                      # n mod 2^(V+1): exact shell V
    # CRT with n = r81 mod 81
    r = next(x + mod2*t for t in range(81) if (x + mod2*t) % 81 == r81)
    level = [r]; share = F(0); hist = []
    for d in range(R+1):
        nxt = []; nc = 0
        for rr in level:
            ch, n = Lb.close(a, rr, V+d, cap)
            if ch is not None: nc += 1; share += F(1, 2**d)
            else: nxt += [rr, rr + 162*(1 << (V+d))]
        hist.append(len(level)-nc); level = nxt
        if not level: break
    print(f"a={a} shell V={V} closed share={float(share):.3f} open by extra depth={hist}", flush=True)
