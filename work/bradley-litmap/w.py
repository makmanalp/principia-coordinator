import sys
from fractions import Fraction
from math import log
from decimal import Decimal as mpf, getcontext
getcontext().prec=60
mlog=lambda x: mpf(x).ln()
L2,L3=mlog(2),mlog(3)
# 1. Rhin threshold
def thr():
    out=[]
    for j in range(2,200):
        ok = mpf(3)*mpf(2)**(j-2) > mpf(j)**mpf('14.3')
        out.append((j,ok))
    bad=[j for j,o in out if not o]
    return max(bad)+1, all(o for j,o in out if j>=max(bad)+1)
print("Rhin threshold (3*2^(j-2)>j^14.3):",thr())
# 2. finite check per d
def finite(d,J=94):
    pairs=[];surv=[]
    for j in range(2,J+1):
        for o in range(1,j+1):
            if 2**(j-1)<3**o<2**j:     # first failure forces this
                D=j*L2-o*L3
                rhs=mpf(abs(d))*j/(3*mpf(2)**(j-2))
                pairs.append((j,o))
                if D<=rhs: surv.append((j,o,float(D/rhs)))
    return pairs,surv
for d in [1,-1,5,7,11,13]:
    p,s=finite(d)
    print("d=",d,"admissible pairs",len(p),"survivors (D<=d*j/(3*2^(j-2)))",[(a,b,round(c,3)) for a,b,c in s])
# 3. brute force slack with true first failure, scope n>=2^(j-1)
def T(x,d):
    return (3*x+d)//2 if x%2 else x//2
def run(d,N=300000,cap=400):
    slack=[];nofail=0
    for n in range(1,N):
        x=n;o=0;j=0
        # R_j = 3^o/2^j ; first failure: R_j<1 (first time, j>=1)
        found=False
        while j<cap:
            if x%2: x=(3*x+d)//2;o+=1
            else: x//=2
            j+=1
            if 3**o<2**j: found=True;break
        if not found: nofail+=1;continue
        if x>=n: slack.append((n,j,o,n>=2**(j-1)))
    return slack,nofail
for d in [1,-1,5,7,11,13]:
    s,nf=run(d)
    ins=[t for t in s if t[3]]
    print("d=",d,"slack total",len(s),"slack in scope n>=2^(j-1)",len(ins),ins[:12],"no first failure within 400 steps:",nf)
    print("   outside-scope examples",[t for t in s if not t[3]][:6])
