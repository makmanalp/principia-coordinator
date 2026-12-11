# explicit shell-shift cells at an integer centre: class (k mod per*2^(m-2), u mod 2^m), depth D=m-2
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
            if best is None or m<best[0]: best=(m,pos[x],j)
    return best
hs=int(sys.argv[1]); per=int(sys.argv[2]); B0=82+288*hs
memo={}
def cyc(n,x0):
    # fast: precompute up to 400 then periodic with period per (both cycle lengths divide per)
    key=(n,x0)
    if n>600:
        q,r=divmod(n-400,per); v,o=cyc(400+r,x0); v2,o2=cyc(400+r+per,x0); return v,o+q*(o2-o)
    if key not in memo:
        x=x0;o=0
        for _ in range(n): o+=x%2; x=T(x)
        memo[key]=(x,o)
    return memo[key]
def arms(k,u):
    n=k+5; (zl,ol)=cyc(n,B0); (zu,ou)=cyc(n,9*B0-1)
    return 9*3**ol*u+zl, 81*3**ou*u+zu
def sig(k,u,D,helpers):
    X,Y=arms(k,u); ox=orb(X,D); oy=orb(Y,D)
    f=next((i for i in range(D+1) if ox[i]==oy[i]),None)
    hits=[]
    for (j,i) in helpers:
        Xc,Yc=arms(k-j,3**i*u)
        m1=fm(ox,orb(Xc,D)); 
        if m1 is None: continue
        m2=fm(oy,orb(Yc,D))
        if m2 is None: continue
        hits.append((j,i,m1[1:],m2[1:]))
    return (f,tuple(hits))
random.seed(7)
helpers=[(1,0),(2,0),(2,1),(3,0),(3,1)]
# brute-force check of arms on real callers
for _ in range(20):
    k=random.randrange(50,700); u=random.getrandbits(40)|1; b=82+288*(hs+(1<<k)*u)
    assert (orb(b,k+5)[-1],orb(9*b-1,k+5)[-1])==arms(k,u)
for m in (6,8,10,12):
    D=m-2; P=per*(1<<(m-2)); cov=fus=mism=0; NS=3000; ex=None
    for _ in range(NS):
        k0=60+random.randrange(P); u0=random.randrange(1<<m)|1
        s0=sig(k0,u0,D,helpers)
        for _ in range(3):
            s=sig(k0+P*random.randrange(1,4),u0+(random.getrandbits(80)<<m),D,helpers)
            if s!=s0: mism+=1
        if s0[0] is not None: fus+=1
        elif s0[1]:
            cov+=1
            if ex is None or len(str(s0))<len(str(ex[2])): ex=(k0%P,u0,s0)
    print("m=%d depth<=%d period(k)=%d: fused %.3f helper-only %.3f lift-mismatches %d ; example"%(m,D,P,fus/NS,cov/NS,mism),ex)
