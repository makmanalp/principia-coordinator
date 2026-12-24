import sys
from math import log
sys.set_int_max_str_digits(0)
d=12000; n=86; k=35; L=44030
N=7**k*3**(n-2*k)
Kmax=10**10499; K0=10**2000
print("C5 2dK^2+2 < 3^(L-10):", 2*d*Kmax**2+2 < 3**(L-10))
print("U=3^44020: hBL 8U<3^L:", 8*3**44020 < 3**L)
print("C2 hk via k <= (n-1)*0.415037:", 10**6*k <= 415037*(n-1), " 2-beta=",2-log(3)/log(2))
# hnum with T = floor(0.46211*d*K)+1 <= 46211*d*K/10^5 + 1 ; check at K0 and Kmax, and the K-free ratio
def hnum_ok(K):
    T=(46211*d*K)//10**5+1
    return T*N + 3**n*(N*(n+1)+2*L+n) < 3**n*K
print("hnum at K0, Kmax:", hnum_ok(K0), hnum_ok(Kmax))
print("C3 ratio 46211 d N /(10^5 3^n) = %.4f"%(46211*d*N/(10**5*3**n)))
# hT: T*Lambda >= 0.46211*d*K*Lambda >= 0.46211 (C1: dKLambda>=1) vs (2/3)(ln2+1/K)
print("0.46211 > (2/3)ln2 + (2/3)/K0:", 0.46211 > 2/3*log(2) + 1e-300, " (2/3)ln2=%.8f"%(2/3*log(2)))
print("C1: 8230 < 12000*ln2 =", 12000*log(2), 8230 < 12000*log(2))
