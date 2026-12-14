#!/usr/bin/env python3
"""Note n-aae3c232f0, small identities of sections 2, 6, 7 (stdlib). Dingus52.
(a) T^2(4x)=x, T^2(4x-1)=9x-1 and the index ranges of the telescoping in section 2.
(b) 1/w(n)=n^3/sigma_3(n)=sum_{d|n}c(d), |c(d)|<=d^-3 (exact fractions, n<=3000).
(c) E8 theta at beta=a/q, height 1/(2X): |Theta|*(q/(2X))^4 -> 1 (shell counts 240 sigma_3), and off-centre decay.
(d) section 7/8 table: losses and C_j for j=4..16 (j=18 with arg 18)."""
import sys, cmath, math
from fractions import Fraction as F
def T(n): return n//2 if n%2==0 else (3*n+1)//2
ok=all(T(T(4*x))==x and T(T(4*x-1))==9*x-1 for x in range(1,20000))
X=729*10**6; rng=[(4*(81*t+2)-1, 9*(81*t+2)-1, 9*(81*t+2)+2) for t in (X//729, 2*X//729-1)]
print("(a) T^2 identities on x<20000:",ok,"; indices at Y=X/729 ends, as multiples of X:",[[round(v/X,4) for v in r] for r in rng])
N=3000
s3=[0]*(N+1)
for d in range(1,N+1):
    for k in range(d,N+1,d): s3[k]+=d**3
g=[None]+[F(n**3,s3[n]) for n in range(1,N+1)]
c=[None]+[F(0)]*N
for n in range(1,N+1):   # c = g - sum_{d|n,d<n} c(d)
    c[n]=g[n]-sum((c[d] for d in range(1,n) if n%d==0),F(0)) if n<=400 else None
viol=[n for n in range(1,401) if abs(c[n])>F(1,n**3)]
print("(b) Moebius inversion c=g*mu on n<=400: violations of |c(d)|<=d^-3:",viol[:5],"; max |c(d)| d^3 =",float(max(abs(c[n])*n**3 for n in range(1,401))),"; c(1)=",c[1])
Xh=300; NN=60*Xh
s=[0]*(NN+1)
for d in range(1,NN+1):
    for k in range(d,NN+1,d): s[k]+=d**3
def theta(beta):
    tot=1+0j
    for n in range(1,NN+1):
        tot+=240*s[n]*cmath.exp(-math.pi*n/Xh+2j*math.pi*beta*n)   # e^{-pi Q/X} e(beta Q), Q=n
    return tot
print("(c) |Theta_X(a/q+eta,0)| / (2X/h)^4 with h=q(1+X|eta|), X=%d:"%Xh)
for (a,q) in ((0,1),(1,2),(1,3),(2,5),(3,7),(5,12),(4,17)):
    row=[]
    for xe in (0,0.5,1,2,4):
        eta=xe/Xh; h=q*(1+xe); row.append("%.3f"%(abs(theta(a/q+eta))/(2*Xh/h)**4))
    print("   a/q=%d/%d: X*eta=0,0.5,1,2,4 ->"%(a,q)," ".join(row))
jmax=int(sys.argv[1]) if len(sys.argv)>1 else 16
def tau1(n,cap):
    t=0
    while n!=1 and t<=cap: n=T(n); t+=1
    return t if n==1 else 10**9
print("(d) j, N, losses, C_j, C_j/(NM), sqrt(j)C_j/(NM)   [note table: 7,23,72,272,982,3771,14552,56033 ; 7,83,728,5468,42466,327041,2536348,19505271]")
for j in range(4,jmax+1,2):
    Nn=2**j; r=j//2; M=2**(j-r); u=[0]*(2**r); losses=0
    for n in range(Nn+1,2*Nn+1):
        if tau1(n,5*j)<=5*j and tau1(2*n-1,5*j+1)>5*j+1:
            losses+=1; u[n%(2**r)]+=1
    C=sum(a*(M-a) for a in u)
    print("   j=%d N=%d losses=%d C_j=%d  C_j/(NM)=%s=%.5f  sqrt(j)*C_j/(NM)=%.4f"%(j,Nn,losses,C,F(C,Nn*M),C/(Nn*M),math.sqrt(j)*C/(Nn*M)))
    sys.stdout.flush()
