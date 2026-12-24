"""Lemma 5 of erichou's outline: maxima of f, brackets, tangent bounds, subcell lower bound,
and rigorous enclosures of I_1, I_2 for several P (piecewise, concavity-based)."""
from fractions import Fraction as Fr
import sys, decimal
sys.path.insert(0, "<repo>/work/p439-eric-outline")
from ivl import log, add, scale, neg

def mk(t: Fr):
    w1, w2, w3 = Fr(1, 2) - t, Fr(1, 2), Fr(1, 2) + t
    def f(z: Fr):
        return add(scale(w1, log(abs(z - 49))), scale(w2, log(abs(z - 25))), scale(w3, log(z)), neg(log(1225 - z)))
    def fp(z: Fr) -> Fr:
        return w1 / (z - 49) + w2 / (z - 25) + w3 / z + 1 / (1225 - z)
    return f, fp

def bracket(fp, a: Fr, b: Fr, it=60):
    assert fp(a) > 0 > fp(b)
    for _ in range(it):
        m = (a + b) / 2
        if fp(m) > 0: a = m
        else: b = m
    return a, b

def maxbound(f, fp, a, b):
    """upper bound of max f on (a,b) containing the critical point; tangent at a (concave)."""
    fa = f(a)
    return fa[1] + fp(a) * (b - a), f(b)[0]  # (upper bound for max, a lower bound from a point)

t0 = Fr(5, 1024)
f, fp = mk(t0)
# brackets stated by erichou
for (lo, hi) in [(Fr("10.716200867"), Fr("10.716200868")), (Fr("38.998908531"), Fr("38.998908532"))]:
    print("stated bracket", float(lo), float(hi), "f'(lo)>0:", fp(lo) > 0, " f'(hi)<0:", fp(hi) < 0)
    ub, lb = maxbound(f, fp, lo, hi)
    print("   max f < %.9f  (and >= %.9f)" % (float(ub), float(lb)))
print("max on (0,25) < -277/100:", maxbound(f, fp, Fr("10.716200867"), Fr("10.716200868"))[0] < Fr(-277, 100))
print("max on (25,49) < -2769/1000:", maxbound(f, fp, Fr("38.998908531"), Fr("38.998908532"))[0] < Fr(-2769, 1000))
for z in (Fr(24336, 625), Fr(625, 16)):
    v = f(z)
    print("f(%s)=[%.9f,%.9f] > -6923/2500=%.6f : %s" % (z, float(v[0]), float(v[1]), -6923/2500, v[0] > Fr(-6923, 2500)))
print("(41.24-35)^2 =", (Fr(4124,100)-35)**2, " (41.25-35)^2 =", (Fr(4125,100)-35)**2)
print("concavity: w3/49^2 > 1/1176^2:", Fr(517,1024)/49**2 > Fr(1, 1176**2))
# t-table of the remark
print("\nt-table (my own brackets):")
for t in (Fr(0), Fr(4, 1024), Fr(5, 1024), Fr(8, 1024)):
    f, fp = mk(t)
    out = []
    for (a, b) in ((Fr(1), Fr(24)), (Fr(26), Fr(48))):
        lo, hi = bracket(fp, a, b)
        out.append(float(f(lo)[0]))
    d = Fr(28,25) + (Fr(1,2)+3*t)*Fr(693147180559945309,10**18) + t*Fr(1098612288668109691,10**18)
    print(" t=%-8s max(0,25)=%.6f  max(25,49)=%.6f" % (t, out[0], out[1]))

# crossing t*
def diff(t):
    f, fp = mk(t)
    m1 = f(bracket(fp, Fr(1), Fr(24))[0])[0]; m2 = f(bracket(fp, Fr(26), Fr(48))[0])[0]
    return m1 - m2
a, b = Fr(4, 1024), Fr(5, 1024)
for _ in range(25):
    m = (a + b) / 2
    if diff(m) > 0: a = m
    else: b = m
print("crossing t* ~ %.7f" % float(a))
