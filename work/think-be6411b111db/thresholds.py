# n_1(r,H,J): least n with  R0 > 864 * F * prod_{k=1..m}(1+1/(6k+2)),  m = J+U+5,
# R0 = K_r lam^n/(|C| + 2^d (2/3)^J), K_r = 324*3^{a_r}/2^r, U = 7n+a_r, exact rational arithmetic
# except F, which is replaced by a rational upper bound.
from fractions import Fraction as Fr
import math
CYC17=[-17,-25,-37,-55,-82,-41,-61,-91,-136,-68,-34]
A=[sum(1 for x in CYC17[:r] if x%2) for r in range(11)]
lam=Fr(2187,2048)
def Fbound(H,d,C):
    # exp(2^(H+d)/(|C|-1/5)) * 1.5^(H+d), rounded up to a rational
    v=math.exp(2**(H+d)/(abs(C)-0.2))*1.5**(H+d)
    return Fr(math.ceil(v*1000)+1,1000)
def prodbound(m):
    # prod_{k<=m}(1+1/(6k+2)) <= (e*m)^(1/6); use float with 1e-9 slack, m>=1
    return Fr(math.ceil((math.e*m)**(1/6)*10**6)+1,10**6)
def n1(r,H,J):
    x=CYC17[r]; d=1 if x%2 else 0; C=x+1+d; K=Fr(324*3**A[r],2**r)
    n=0
    while True:
        U=7*n+A[r]
        R0=K*lam**n/(abs(C)+2**d*Fr(2,3)**min(J,11))
        if R0>864*Fbound(H,d,C)*prodbound(J+U+5): return n
        n+=1
for J in (11,100,10**4,10**8,10**16):
    print("J=",J,[[n1(r,H,J) for H in (1,2,3)] for r in range(11)])
# check prod bound numerically
p=1.0
for k in range(1,200001):
    p*=1+1/(6*k+2)
    if k in (1,10,1000,200000): print(k,p,(math.e*k)**(1/6))
