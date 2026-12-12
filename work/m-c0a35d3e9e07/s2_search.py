# Search for replacement gate paths (ThreeHeightSixGateCertificates.Gate grammar, EEven menu)
# from T^13(b_j) to T^13(9 b_j - 1), b_j = 1234 + 663552 j, all forms affine in j, exact integers.
import sys, time
from math import gcd
B0,BS=1234,663552
C0,CS=3700,1990656
QL=13
def T(a,s):
    assert s%2==0
    return (a//2,s//2) if a%2==0 else ((3*a+1)//2,3*s//2)
def Tn(a,s,n):
    for _ in range(n): a,s=T(a,s)
    return a,s
def avoids(a,b,m,r):
    g=gcd(b,m); return a%g!=r%g
def cls(a,s):
    """EEven menu class of helper form (a,s), or None. Includes Safe (row-224 branch)."""
    if a%288!=244 or s%288: return None
    if not avoids(a,s,1024,20): return None
    if a%576==244 and s%576==0: return 'h3'
    if a%1152==1108 and s%1152==0: return 'h4'
    if a%2304==1684 and s%2304==0: return 'h5'
    if a%4608==532 and s%4608==0: return 'h7+'
    return None
def hitsC(a,s): return (a-C0)%gcd(s,CS)==0
MAXC=2**34*B0; MAXS=2**34*BS
def moves(a,s,qmax,allowC=False):
    """all gates enterable at point (a,s): yields (helperform, q, backwards, class, newpoint)"""
    level=[(a,s)]
    for q in range(1,qmax+1):
        nl=[]
        for (x,t) in level:
            nl.append((2*x,2*t))  # no size pruning: odd back-steps can shrink again
            if (2*x-1)%3==0 and t%3==0: nl.append(((2*x-1)//3,2*t//3))
        level=nl
        for (x,t) in level:
            # forward gate: A = H
            k=cls(x,t)
            if k and x<=MAXC and t<=MAXS and (allowC or not hitsC(x,t)):
                yield ((x,t),q,False,k,Tn(9*x-1,9*t,q))
            # backward gate: A = 9H-1
            if x%9==8 and t%9==0:
                h=((x+1)//9,t//9); k=cls(*h)
                if k and h[0]<=MAXC and h[1]<=MAXS and (allowC or not hitsC(*h)):
                    yield (h,q,True,k,Tn(h[0],h[1],q))
def bfs(start,depth,qmax,cap=10**9):
    seen={start:None}; frontier=[start]
    for d in range(depth):
        nf=[]
        for p in frontier:
            for (h,q,bw,k,np_) in moves(p[0],p[1],qmax):
                if np_ not in seen:
                    seen[np_]=(p,h,q,bw,k); nf.append(np_)
            if len(seen)>cap: break
        frontier=nf
        print('depth',d+1,'points',len(seen),file=sys.stderr,flush=True)
    return seen
def path(seen,p):
    out=[]
    while seen[p] is not None:
        prev,h,q,bw,k=seen[p]; out.append((h,q,bw,k)); p=prev
    return out[::-1]
if __name__=='__main__':
    qmax=int(sys.argv[1]); d1=int(sys.argv[2]); d2=int(sys.argv[3])
    X0=Tn(B0,BS,QL); Y0=Tn(9*B0-1,9*BS,QL)
    print('X0',X0,'Y0',Y0)
    t=time.time()
    S=bfs(X0,d1,qmax); G=bfs(Y0,d2,qmax)
    meet=set(S)&set(G)
    print('meets',len(meet),'time',round(time.time()-t,1))
    res=[]
    for m in meet:
        p1=path(S,m); p2=path(G,m)
        # goal-side gates are traversed in reverse: flip orientation
        p2r=[(h,q,not bw,k) for (h,q,bw,k) in p2[::-1]]
        res.append(p1+p2r)
    res.sort(key=lambda p:(len(p),max(h[0] for h,_,_,_ in p)))
    for p in res[:15]: print(len(p),p)
