"""near half of shell V: sub-shell V' and w' mod 2^t (w' odd): how many classes have a helper on the U root / close."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "row314-low"))
import lib314 as Lb
from fractions import Fraction as F
a, V, V2lo, V2hi, t, cap = map(int, sys.argv[1:7])
Gam = (a+3)//2; r81 = Lb.r81_of(a)
for V2 in range(V2lo, V2hi+1):
    K = V + V2 + 2 + t; mod = 1 << K
    nu_ = 0; ncl = 0; forms = {}; chains = {}
    for wp in range(1, 1 << t, 2):
        w = ((pow(2, V2+2) * wp - 1) * pow(3**V, -1, mod)) % mod
        nn = ((pow(2, V) * w - 1) * pow(3**Gam, -1, mod)) % mod
        r = next(nn + mod*s for s in range(81) if (nn + mod*s) % 81 == r81)
        L, U, B0, A = Lb.roots(a, r, K-1); S = 9 << A
        hu = Lb.helpers(U[0], U[1], B0, A)
        if hu:
            nu_ += 1
            for (al, aa, b, sd, o) in hu:
                key = (str(F((1<<aa)*3**b, S)), str(F(al)-F((1<<aa)*3**b, S)*B0), sd)
                forms.setdefault(key, []).append(wp)
            ch, cnt = Lb.close(a, r, K-1, cap)
            if ch is not None:
                ncl += 1
                chains.setdefault(" | ".join(f"{F((1<<aa)*3**b, S)}:{F(al)-F((1<<aa)*3**b, S)*B0}" for (al,aa,b) in ch), []).append(wp)
    print(f"a={a} V={V} V'={V2} w' mod 2^{t}: U-root has a helper in {nu_}/{1<<(t-1)} classes, closed {ncl}", flush=True)
    for k_, v_ in sorted(forms.items(), key=lambda z: -len(z[1]))[:6]: print("     helper", k_, "w'=", v_[:8])
    for k_, v_ in chains.items(): print("     CHAIN", k_[:200], "w'=", v_[:8])
