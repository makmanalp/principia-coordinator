# integer centre h* (even): shells h=h*+2^k u, u odd. B=82+288h. Shell-shift helpers c=B(k-j, 3^i u), 3^i<2^j.
import sys, random
from collections import Counter
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def orb(n,steps):
    o=[n]
    for _ in range(steps): n=T(n); o.append(n)
    return o
def fm(oa,ob):
    pos={}
    for i,x in enumerate(oa): pos.setdefault(x,i)
    best=None
    for j,x in enumerate(ob):
        if x in pos and x>2:
            m=max(pos[x],j)
            if best is None or m<best: best=m
    return best
def run(hs,UB,DM,J,NS,seed=5,klo=60,khi=120,verbose=True):
    random.seed(seed)
    B0=82+288*hs
    def cyc(n,x):
        o=0
        for _ in range(n):
            o+=x%2; x=T(x)
        return x,o
    cache={}
    def arms(k,u):
        n=k+5
        if n not in cache: cache[n]=(cyc(n,B0),cyc(n,9*B0-1))
        (zl,ol),(zu,ou)=cache[n]
        return 9*3**ol*u+zl, 81*3**ou*u+zu
    # sanity: formula vs brute force
    for k in (klo,klo+7):
        u=random.getrandbits(50)|1; b=82+288*(hs+(1<<k)*u)
        assert (orb(b,k+5)[-1],orb(9*b-1,k+5)[-1])==arms(k,u)
    R=[];hist=Counter()
    for _ in range(NS):
        k=random.randrange(klo,khi); u=random.getrandbits(UB)|1
        X,Y=arms(k,u); ox=orb(X,DM); oy=orb(Y,DM)
        f=next((i for i in range(DM+1) if ox[i]==oy[i] and ox[i]>2),None)
        best=None;bw=None
        for j in range(1,J+1):
            i=0
            while 3**i<2**j:
                Xc,Yc=arms(k-j,3**i*u)
                m1=fm(ox,orb(Xc,DM))
                if m1 is not None:
                    m2=fm(oy,orb(Yc,DM))
                    if m2 is not None:
                        m=max(m1,m2)
                        if best is None or m<best: best=m;bw=(j,i)
                i+=1
        R.append((f,best)); 
        if best is not None and f is None: hist[bw]+=1
    out=[]
    D=20
    while D<=DM:
        F=sum(1 for f,h in R if f is not None and f<=D)
        HU=sum(1 for f,h in R if not(f is not None and f<=D) and h is not None and h<=D)
        HA=sum(1 for f,h in R if h is not None and h<=D)
        out.append((D,round(F/NS,3),round(HU/NS,3),round(HA/NS,3)))
        D*=2
    return out,hist
if __name__=="__main__":
    DM=int(sys.argv[1]); NS=int(sys.argv[2]); J=int(sys.argv[3])
    for hs in map(int,sys.argv[4:]):
        out,hist=run(hs,DM+200,DM,J,NS)
        print("h*=%d"%hs," (D, fused, helper-only, helper-any):",out," top helper (j,i):",hist.most_common(6))
