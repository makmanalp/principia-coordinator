"""near half of shell V at a: sub-shells V' (3^V w + 1 = 2^(V'+2) w'), both classes of w' mod 4; BFS close, chain as affine in B."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "row314-low"))
import lib314 as Lb
from fractions import Fraction as F
a, V, V2lo, V2hi, cap = map(int, sys.argv[1:6])
Gam = (a+3)//2; r81 = Lb.r81_of(a)
for V2 in range(V2lo, V2hi+1):
    # p_V: w = -3^-V ; n = (2^V w - 1)/3^Gam ; sub-shell: 3^V w + 1 = 2^(V2+2) w', w' odd, class w' mod 4
    K = V + V2 + 2 + 2          # bits of n fixed: n mod 2^K
    mod = 1 << K
    for wp in (1, 3):
        w = ((pow(2, V2+2) * wp - 1) * pow(3**V, -1, mod)) % mod
        nn = ((pow(2, V) * w - 1) * pow(3**Gam, -1, mod)) % mod
        r = next(nn + mod*t for t in range(81) if (nn + mod*t) % 81 == r81)
        far2 = (pow(3, V2+1, 4) * wp) % 4 == 1
        ch, cnt = Lb.close(a, r, K-1, cap)
        L, U, B0, A = Lb.roots(a, r, K-1)
        S = 9 << A; out = []
        if ch is not None:
            for (al, aa, b) in ch:
                row = {244:'224',82:'314'}.get(al%288, '303' if al%144==91 else '?')
                sl = F((1<<aa)*3**b, S)
                out.append(f"{row}:{sl}:{F(al)-sl*B0}")
        print(f"V={V} V'={V2} w'%4={wp} far2={far2} {' | '.join(out) if ch is not None else 'OPEN '+str(cnt)}", flush=True)
