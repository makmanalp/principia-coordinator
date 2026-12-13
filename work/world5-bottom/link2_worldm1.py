import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import replay2 as rp, classify as cl
R = rp.Replay(sys.argv[1])
c1 = F(-89018245550246711246)
idx, hd, p, path = R.pick((c1 - 2098) / 2304)
print("header", idx, hd, "p", p, " value check", rp.val(hd, p) == c1)
fee = hd[2]
def walk(i, u, bound_abs, ok_abs):
    n = R.book[i]; c, s, f = n["claim"]; here = f * rp.val((c, s), u)
    for (g, prior) in n["edges"]:
        gv = rp.val(g[0], u)
        if prior is None:
            yield gv, ok_abs and abs(gv) <= abs(here)
        else:
            j = n["deps"][prior]; dc, ds, dfee = R.hdr[j]
            q = (g[0][0] - dc) // ds + (g[0][1] // ds) * u
            yield from walk(j, q, None, ok_abs and abs(dfee * gv) <= abs(here))
for c, ok in walk(idx, p, None, True):
    N = (-c).numerator
    la, lb = rp.label(N, -1), rp.label(9 * N + 1, -1)
    print("%-36s labels %3d/%-3d %-5s |c|<=fee|c1|:%s abs-chain:%s piece %s" % (c, la, lb, "TRUE" if la == lb else "FALSE",
          abs(c) <= fee * abs(c1), ok, cl.piece(c)))
