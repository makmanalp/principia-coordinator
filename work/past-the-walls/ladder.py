"""For each height a: closed share of shells V in a range (R extra levels), and the w mod 4 class that closes at extra depth 1.
usage: ladder.py aLo aHi Vlo Vhi R cap"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "row314-low"))
from fractions import Fraction as F
import lib314 as Lb
alo, ahi, Vlo, Vhi, R, cap = map(int, sys.argv[1:7])
for a in range(alo, ahi+1):
    Gam = (a+3)//2; r81 = Lb.r81_of(a); row = []
    for V in range(Vlo, Vhi+1):
        mod2 = 1 << (V+1); nu = (-pow(3**Gam, -1, mod2)) % mod2
        x = (nu + (1 << V)) % mod2
        r = next(x + mod2*t for t in range(81) if (x + mod2*t) % 81 == r81)
        level = [r]; share = F(0); d1 = ""
        for d in range(R+1):
            nxt = []
            for rr in level:
                ch, n = Lb.close(a, rr, V+d, cap)
                if ch is not None:
                    share += F(1, 2**d)
                    if d == 1:
                        w = (3**Gam*rr + 1) >> V
                        d1 += "w%d(%s)" % (w % 4, "far" if (w + pow(3, -V, 4)) % 4 else "near")
                else: nxt += [rr, rr + 162*(1 << (V+d))]
            level = nxt
            if not level: break
        row.append("%d:%.2f%s" % (V, float(share), d1))
    print(f"a={a} " + " ".join(row), flush=True)
