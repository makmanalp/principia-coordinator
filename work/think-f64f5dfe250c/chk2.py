import random, math
from collections import Counter
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
random.seed(11)
def member(n,L,clock):
    x=n
    for j in range(clock):
        x=T(x)
        if x<n: return None
    return x
for L in (40,64):
    # 3-adic residues of members (no ray condition)
    S=[]
    while len(S)<20000 if L==40 else len(S)<5000:
        n=random.getrandbits(L-1)|(1<<(L-1))
        if member(n,L,L) is not None: S.append(n)
    N=len(S)
    for m in (3,9,27):
        c=Counter(n%m for n in S); chi=sum((c[r]-N/m)**2/(N/m) for r in range(m))
        print("L",L,"n mod",m,"chi2",round(chi,1),"dof",m-1, "min/max share*m",round(min(c[r] for r in range(m))*m/N,3),round(max(c.values())*m/N,3))
# short clock theorem sanity: X_delta, delta=1/4 and 1/2: share with T^j n < n for some j<=L ; and share dropping below n/16 within L
for L,delta in ((64,0.5),(96,0.5),(128,0.5),(96,0.25),(128,0.25)):
    cl=int((1-delta)*L); S=[]; tr=0
    while len(S)<3000:
        tr+=1
        n=random.getrandbits(L-1)|(1<<(L-1))
        if member(n,L,cl) is not None: S.append(n)
    d1=d16=0
    for n in S:
        x=n; m=n
        for j in range(L):
            x=T(x); m=min(m,x)
        d1+= m<n; d16+= m*16<n
    print("L",L,"delta",delta,"share of X_delta",round(len(S)/tr,4),"drop below n within L:",round(d1/3000,3),"below n/16:",round(d16/3000,3))
