import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import replay2 as rp, classify as cl
R = rp.Replay(sys.argv[1])
c1 = F(40578445134117546908666, 5)
idx, hd, p, path = R.pick((c1 - 2098) / 2304)
terms = R.terminals(idx, p)
uniq = {}
for x in terms: uniq.setdefault(x["c"], x)
false = []
for c, x in sorted(uniq.items()):
    N = (5 * c).numerator
    la, lb = rp.label(N, 5), rp.label(9 * N - 5, 5)
    if la != lb: false.append((c, la, lb))
print("distinct terminals", len(uniq), "false", len(false))
def ray29(c):
    t = (c - 5004055690642) / 2972033482752
    return t if t.denominator % 2 and t.denominator % 3 else None
for c, la, lb in false:
    h = (c - 82) / 288
    print("%-48s %3d/%-3d %-8s c/c1=%.3e  mod147456!=65170:%s ray29 t=%s" % (c, la, lb, cl.piece(c), float(c / c1),
          rp.res(c, 147456) != 65170, ray29(c)))
