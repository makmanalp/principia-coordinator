# exact-integer replay: child chain vs actual arms, gap-three family
import random,sys
from fractions import Fraction
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def child(d,z,e):
    if z%2==0:
        nz = (3*z+1-3**d)//2 if e else z//2
        return (d, abs(nz) if d==0 else nz)
    if e:
        if d==0: return (1,(1-3*z)//2)
        nz=(z-3**(d-1))//2
        return (d-1, abs(nz) if d-1==0 else nz)
    return (d+1,(3*z+1)//2)
def sigma(x):
    n=0
    while x!=1: x=T(x); n+=1
    return n
def run(L,R,d,z,steps):
    """drive chain by parity of R; keep L=3^d R+z (swap arms as the chain does). return first hit clock of (0,0) and first numeric meeting clock"""
    hit=None; meet=None
    for n in range(steps+1):
        assert L==3**d*R+z, (L,R,d,z)
        if meet is None and L==R: meet=n
        if (d,z)==(0,0):
            hit=n; break
        e=R%2
        nd,nz=child(d,z,e)
        L2,R2=T(L),T(R)
        if L2!=3**nd*R2+nz: L2,R2=R2,L2   # swap / abs
        L,R,d,z=L2,R2,nd,nz
    return hit,meet
if __name__=='__main__':
    random.seed(1)
    # 1. normalisation: after 13+h steps arms are 3^(h+8)w-1, 3^(h+5)w-1 ; chain state (3,26) then (3,13)
    cnt=0
    for h in range(0,12):
        for _ in range(200):
            w=random.getrandbits(random.choice([8,30,200]))|1
            m=(2**(h+9)*w-4)
            if m%27: 
                # need 4+27k = 2^(h+9) w : solve w mod 27
                w0=(4*pow(2**(h+9),-1,27))%27
                w=w0+27*(w//27) 
                if w%2==0: w+=27
                m=2**(h+9)*w-4
            k=m//27; B=10+144*k
            L,R,d,z=9*B-1,B,2,-1
            for n in range(13+h):
                e=R%2; d,z=child(d,z,e); L,R=T(L),T(R)
                if L!=3**d*R+z: L,R=R,L
                assert L==3**d*R+z
            assert (d,z)==(3,26) and R==3**(h+5)*w-1 and L==3**(h+8)*w-1,(h,w,d,z)
            e=R%2; assert e==0
            assert child(d,z,e)==(3,13)
            cnt+=1
    print('normalisation ok on',cnt,'inputs: state (3,26) at clock 13+h, (3,13) at 14+h')
    # 2. integer criterion: equal-clock numeric meeting <=> sigma parity equal ; chain hit => meeting
    tot=0;hitc=0;meetc=0;coinc=0
    for _ in range(4000):
        h=random.randrange(0,6); w=random.getrandbits(random.choice([6,12,20,40]))|1
        w0=(4*pow(2**(h+9),-1,27))%27; w=w0+27*(w//27)
        if w%2==0: w+=27
        k=(2**(h+9)*w-4)//27; B=10+144*k
        sa,sb=sigma(B),sigma(9*B-1)
        hit,meet=run(9*B-1,B,2,-1,max(sa,sb)+5)
        tot+=1
        assert (meet is not None)==((sa-sb)%2==0)
        if hit is not None: 
            hitc+=1; assert meet is not None and meet<=hit
        if meet is not None: meetc+=1
        if meet is not None and hit is None: coinc+=1
    print('criterion ok on',tot,'inputs; meet',meetc,'chain hit (0,0)',hitc,'numeric meeting without chain hit',coinc)
