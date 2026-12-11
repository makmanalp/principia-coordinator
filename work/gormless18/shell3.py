# direct post-regime simulation via the verified regime formula; larger depth; periodicity test
import sys, random
from collections import Counter
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def orb(n,steps):
    o=[n]
    for _ in range(steps): n=T(n); o.append(n)
    return o
CL=orb(-110,11+11)  # index n -> T^n(-110); periodic (period 11) from n>=1
CU=orb(-991,19+11)
def cyc(n,base,pre):  # value and odd count after n steps
    L=CL if base==-110 else CU
    if n<=pre: v=L[n]; o=sum(1 for x in L[:n] if x%2)
    else:
        q,r=divmod(n-pre,11); v=L[pre+r]; o=sum(1 for x in L[:pre] if x%2)+7*q+sum(1 for x in L[pre:pre+r] if x%2)
    return v,o
def arms(k,u):
    n=k+5
    zl,ol=cyc(n,-110,1); zu,ou=cyc(n,-991,19)
    return 3**(1+ol)*u+zl, 3**(3+ou)*u+zu
def fm(oa,ob):
    pos={}
    for i,x in enumerate(oa): pos.setdefault(x,i)
    best=None
    for j,x in enumerate(ob):
        if x in pos and x>2:
            m=max(pos[x],j)
            if best is None or m<best: best=m
    return best
def status(k,u,D,J):
    X,Y=arms(k,u); ox=orb(X,D); oy=orb(Y,D)
    f=next((i for i in range(D+1) if ox[i]==oy[i]),None)
    best=None;bj=None
    for j in range(1,J+1):
        if k-2*j<30: break
        Xc,Yc=arms(k-2*j,u)
        m1=fm(ox,orb(Xc,D))
        if m1 is None: continue
        m2=fm(oy,orb(Yc,D))
        if m2 is None: continue
        m=max(m1,m2)
        if best is None or m<best: best=m;bj=j
    return f,best,bj
mode=sys.argv[1]
random.seed(3)
if mode=="check":
    # formula vs brute force
    bad=0
    for k in range(43,90):
        for u in (5,7,11,13,12345677,2**70+1,2**70+3):
            if ((1<<k)*u)%3!=2: continue
            b=82+288*(((1<<k)*u-2)//3)
            if (orb(b,k+5)[-1],orb(9*b-1,k+5)[-1])!=arms(k,u): bad+=1
    print("formula mismatches",bad)
if mode=="grow":
    UB,DM,J,NS=int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
    R=[]
    while len(R)<NS:
        k=random.randrange(200,400); u=random.getrandbits(UB)|1
        if ((1<<k)*u)%3!=2: continue
        R.append(status(k,u,DM,J))
    D=10
    while D<=DM:
        F=sum(1 for f,h,_ in R if f is not None and f<=D)
        HU=sum(1 for f,h,_ in R if not(f is not None and f<=D) and h is not None and h<=D)
        print("D",D,"fused",round(F/NS,3),"helper-only",round(HU/NS,3),"unpaid",round(1-(F+HU)/NS,3))
        D*=2
    print("best-j hist",sorted(Counter(j for f,h,j in R if h is not None).items()))
if mode=="period":
    # hits with small offset must repeat on k+11*2^(M-2)t, u+2^M r
    tested=ok=ctl=ctln=0
    while tested<40:
        k=random.randrange(60,200); u=random.getrandbits(60)|1
        if ((1<<k)*u)%3!=2: continue
        f,h,j=status(k,u,12,6)
        if h is None or (f is not None): continue
        tested+=1; M=h+3
        for t in (1,2,5):
            k2=k+11*(1<<(M-2))*t; u2=u+(3<<M)*random.randrange(1,10**6)
            f2,h2,j2=status(k2,u2,12,6)
            ok+= (h2==h and f2 is None)
            k3=k+22*t; f3,h3,j3=status(k3,u2,12,6); ctln+=1; ctl+=(h3==h and f3 is None)
    print("periodic repeats",ok,"of",tested*3," | control (k+22t)",ctl,"of",ctln)
