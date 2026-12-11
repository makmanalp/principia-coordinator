# meeting shares of contraction helpers (1,0),(2,1) at integer centres (exact integers; after Gormless18's centre.py)
import sys,random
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
def run(hs,mult,DM,NS,klo,khi,helpers,seed=5):
    random.seed(seed); B0=82+288*hs
    def cyc(n,x):
        o=0
        for _ in range(n): o+=x%2; x=T(x)
        return x,o
    cache={}
    def arms(k,u):
        n=k+5
        if n not in cache: cache[n]=(cyc(n,B0),cyc(n,9*B0-1))
        (zl,ol),(zu,ou)=cache[n]
        return 9*3**ol*u+zl, 81*3**ou*u+zu
    for k in (klo,klo+7):
        u=random.getrandbits(50)|1; b=82+288*(hs+(1<<k)*u)
        assert (orb(b,k+5)[-1],orb(9*b-1,k+5)[-1])==arms(k,u)
    cnt={h:0 for h in helpers}; anyc=0; fus=0
    for _ in range(NS):
        k=random.randrange(klo,khi); u=(random.getrandbits(DM+200)|1)*mult
        X,Y=arms(k,u); ox=orb(X,DM); oy=orb(Y,DM)
        f=any(ox[i]==oy[i] and ox[i]>2 for i in range(DM+1)); fus+=f
        got=False
        for (j,i) in helpers:
            Xc,Yc=arms(k-j,3**i*u)
            if fm(ox,orb(Xc,DM)) is not None and fm(oy,orb(Yc,DM)) is not None: cnt[(j,i)]+=1; got=True
        anyc+=got
    return {h:round(c/NS,3) for h,c in cnt.items()},round(anyc/NS,3),round(fus/NS,3)
if __name__=="__main__":
    DM=int(sys.argv[1]); NS=int(sys.argv[2])
    for a in sys.argv[3:]:
        hs,mult=map(int,a.split(':'))
        print('h*=%d u multiple of %d, depth %d, k in [200,260), %d samples: both arms meet'%(hs,mult,DM,NS),run(hs,mult,DM,NS,200,260,[(1,0),(2,1),(6,0),(12,0)]),flush=True)
