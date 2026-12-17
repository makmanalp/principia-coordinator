# Pandoro132: exact-ish constants for the referee of n-683328858e
from fractions import Fraction as F
import math
from math import log
mpf=float

a=log(3)/log(2); l7=log(7)/log(2)
def CD(rho):
    C=(2-rho)*a+2*rho-3; D=(2-rho)*l7+(2*rho-3)*a; return C,D
C,D=CD(a)
print("a=",a); print("C(a)=",C," D(a)=",D)
kap=a*(C+D)/(C*D)
print("tolerated irrationality exponent mu* = a(C+D)/(CD) at rho=a:",kap)
print("tolerated linear-form exponent tau* = mu*-1:",kap-1)
# the note's rational check
lhs=F(3015,1000)*F(829,1000)*F(1436,1000); rhs=F(15849,10000)*(F(829,1000)+F(1436,1000))
print("3.015*0.829*1.436 =",float(lhs)," 1.5849*(0.829+1.436) =",float(rhs), lhs<rhs)
print("a in (1.5849,1.5850):",mpf('1.5849')<a<mpf('1.5850'), " log2 7<2.8074:", l7<mpf('2.8074'))
print("exponent 3.01/3.015 =",3.01/3.015," 1-1/603=",1-1/603)
# free-alphabet bookkeeping for r levels (same shape as the note's)
import itertools
for r in [2,3,4,5]:
    L=[2**j for j in range(r)]
    pairs=[(x,y) for x in L for y in L if y>=x]
    pd={(p[0]-q[0],p[1]-q[1]) for p in pairs for q in pairs}
    sd={x-y for x in L for y in L}
    Cr=(2-a)*log(len(pairs))/log(2)+(2*a-3)*log(r)/log(2)
    Dr=(2-a)*log(len(pd))/log(2)+(2*a-3)*log(len(sd))/log(2)
    print(f"r={r}: letter pairs {len(pairs)}, pair-diffs {len(pd)}, single diffs {len(sd)}; C_r={float(Cr):.5f} D_r={float(Dr):.5f} CD/(C+D)={float(Cr*Dr/(Cr+Dr)):.5f}; mu needed < {float(a*(Cr+Dr)/(Cr*Dr)):.5f}")
