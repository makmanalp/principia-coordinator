import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "row314-low"))
import lib314 as Lb
from fractions import Fraction as F
a, V, depth = map(int, sys.argv[1:4])
Gam = (a+3)//2; r81 = Lb.r81_of(a)
# near half of shell V: n mod 2^(V+2); then refine by depth more bits; count helpers on U root and L root
K = V+2; mod = 1 << K
w = (-pow(3**V, -1, 4)) % 4
nn = ((pow(2, V) * w - 1) * pow(3**Gam, -1, mod)) % mod
r0 = next(nn + mod*t for t in range(81) if (nn + mod*t) % 81 == r81)
level = [r0]
for d in range(depth+1):
    nxt = []; stats = {}
    for r in level:
        L, U, B0, A = Lb.roots(a, r, K-1+d)
        hu = Lb.helpers(U[0], U[1], B0, A); hl = Lb.helpers(L[0], L[1], B0, A)
        ww = (3**Gam*r + 1) >> V; v2 = 0; t = 3**V*ww + 1
        while t % 2 == 0 and v2 < K+d-V: t //= 2; v2 += 1
        key = (min(v2-2, d), len(hu) > 0)
        stats[key] = stats.get(key, 0) + 1
        if hu and d <= 12:
            S = 9 << A
            print("   U-helper", f"d={d} V'~{v2-2}", [(f"{F((1<<aa)*3**b, S)}", str(F(al)-F((1<<aa)*3**b, S)*B0), sd) for (al, aa, b, sd, o) in hu][:4])
        nxt += [r, r + 162*(1 << (K-1+d))]
    print(f"a={a} V={V} extra depth {d}: classes {len(level)}; (V' cap, U has helper): {sorted(stats.items())}", flush=True)
    level = nxt
