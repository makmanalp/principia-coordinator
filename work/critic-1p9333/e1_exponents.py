# Exact check of the exponent arithmetic in "Angular energy across Collatz scales" (anton, n-51a0e924b9).
# Own code; rational interval arithmetic for gamma = log2(3).
from fractions import Fraction as F
import math
# gamma bounds by integer exponentiation: 2^a < 3^N < 2^(a+1)
N = 10**7
a = (3**N).bit_length() - 1
glo, ghi = F(a, N), F(a + 1, N)
print("gamma in (%s, %s)" % (float(glo), float(ghi)), " width 1e-7")
dlo, dhi = 2 - ghi, 2 - glo
p = F(19333, 10000); l = F(104746, 10**6); h = F(266773, 10**6)
eta0 = F(104747, 10**6); eta1 = F(104749, 10**6); S = F(308166, 10**6)
E = max(h, 1 - 7*l)
print("E(l,h) = max(h,1-7l) =", E, float(E), " 1-7l =", float(1-7*l))
print("allowed 4(2-p) =", float(4*(2-p)), " slack =", float(4*(2-p)-E), " E<4(2-p):", E < 4*(2-p))
print("largest p with this E: 2-E/4 =", float(2 - E/4))
# transported upper exponent (eta1 + dS)/(1-dS): increasing in d -> worst case d = dhi
up = (eta1 + dhi*S)/(1 - dhi*S)
print("end exponent upper bound =", float(up), " < 0.266772:", up < F(266772, 10**6), " < h:", up < h)
print("eta0 > l:", eta0 > l, " margin", float(eta0 - l))
print("1-dS in (%.6f, %.6f)  > 0.872: %s" % (float(1-dhi*S), float(1-dlo*S), 1-dhi*S > F(872,1000)))
# crossing: (gamma + d/2) S - (1+eta1)/2 = (1+gamma/2) S - (1+eta1)/2, increasing in gamma -> worst glo
cr = (1 + glo/2)*S - (1 + eta1)/2
print("crossing gap lower bound =", float(cr), " > 7e-6:", cr > F(7, 10**6))
crhi = (1 + ghi/2)*S - (1 + eta1)/2
print("crossing gap upper bound =", float(crhi))
# section 19 band exponents in base 2^{dn}, n = 1.02 M0
for e in (eta0, eta1):
    x = (1+e)/(2*F(102,100)); print("band exponent base X_n:", float(x), F(1,4) < x < F(3,4))
# range of (n-m)/m over the cuts: n=1.02 M0, m = M0(1 - d u), u in [0,S]
print("(n-m)/m from", 0.02, "to", float((F(2,100)+dhi*S)/(1-dhi*S)), " inside [0.015,4]")
# separation step: need Delta < kappa (1-dS)/(gamma+d/2)
print("mesh bound: Delta < kappa *", float((1-dhi*S)/(ghi + dhi/2)), " (paper uses kappa/10)")
# first-cut numerator: A != 0 needs (1-eta0)/2 < (1+kappa)/2 : always
# optimum of the method: maximise p = 2 - E/4 over l, with eta0=eta1=l (limit), S=(1+l)/(2+gamma), h=(l+dS)/(1-dS)
g = float(glo); d = 2-g
def Eof(l):
    S = (1+l)/(2+g); h = (l+d*S)/(1-d*S); return max(h, 1-7*l), h, S
lo, hi = 0.05, 0.14
for _ in range(200):
    mid = (lo+hi)/2
    e, hh, SS = Eof(mid)
    if hh < 1-7*mid: lo = mid
    else: hi = mid
e, hh, SS = Eof(lo)
print("balanced optimum: l* = %.7f, h* = %.7f, S* = %.7f, E* = %.7f, p* = 2-E*/4 = %.7f" % (lo, hh, SS, e, 2-e/4))
print("2p-3 at p=1.9333:", 2*1.9333-3)
