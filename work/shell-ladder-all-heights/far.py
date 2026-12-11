"""far half of shell V at height a: BFS chain, helpers printed as slope*B + offset (rationals)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "row314-low"))
import lib314 as Lb
from fractions import Fraction as F
alo, ahi, cap = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); Vs = [int(x) for x in sys.argv[4:]]
for a in range(alo, ahi+1, 2):
    Gam = a//2+1; r81 = Lb.r81_of(a)
    for V in Vs:
        K = V+2; mod = 1 << K
        for far in (True, False):
            w = pow(3**V, -1, 4) if far else (-pow(3**V, -1, 4)) % 4
            nn = ((pow(2, V)*w-1)*pow(3**Gam, -1, mod)) % mod
            r = next(nn+mod*s for s in range(81) if (nn+mod*s) % 81 == r81)
            assert (3**Gam*r+1) % (1 << V) == 0 and ((3**Gam*r+1) >> V) % 2 == 1
            ch, cnt = Lb.close(a, r, K-1, cap)
            L, U, B0, A = Lb.roots(a, r, K-1); S = 9 << A; out = []
            if ch is not None:
                for (al, aa, b) in ch:
                    row = {244: '224', 82: '314'}.get(al % 288, '303' if al % 144 == 91 else '?')
                    sl = F((1 << aa)*3**b, S)
                    out.append(f"{row}:{sl*16/9}m{F(al)-sl*B0+sl*2/9:+}")
            print(f"a={a} V={V} {'far ' if far else 'near'} {' | '.join(out) if ch is not None else 'OPEN '+str(cnt)}", flush=True)
