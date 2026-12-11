# helper pair B=82+288h and c=8B+2 (own-1, index 2+8h): cells of h where T^i(B)=T^j(c) and T^k(9B-1)=T^l(9c-1) uniformly
from fractions import Fraction
import random,sys
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def it(x,k):
    for _ in range(k): x=T(x)
    return x
def orbit(a,b):
    out=[(a,b)]
    while a%2==0 and len(out)<400:
        if b%2==0: a,b=a//2,b//2
        else: a,b=(3*a)//2,(3*b+1)//2
        out.append((a,b))
    return out
def meet(a1,b1,a2,b2):
    o1=orbit(a1,b1); o2=orbit(a2,b2); s={f:i for i,f in enumerate(o1)}
    hit=[(s[f],j) for j,f in enumerate(o2) if f in s]
    return min(hit) if hit else None
def dens(r0,m0,MMAX,keep):
    tot=Fraction(0); stack=[(r0,m0)]
    while stack:
        r,m=stack.pop()
        B0=82+288*r; Bs=288*2**m
        p=meet(Bs,B0,8*Bs,8*B0+2); q=meet(9*Bs,9*B0-1,72*Bs,72*B0+17)
        if p and q:
            tot+=Fraction(2**m0,2**m); keep.append((r,m)+p+q)
        elif m<MMAX: stack+=[(r,m+1),(r+2**m,m+1)]
    return tot
random.seed(3)
for r0,m0 in ((0,1),(1,2),(3,3),(7,3)):
    k=[]; t=dens(r0,m0,int(sys.argv[1]),k)
    print("h=%d mod %d: share %.5f (%s) ncells %d"%(r0,2**m0,float(t),t,len(k)))
    print("   coarsest:",sorted(k,key=lambda z:z[1])[:6])
    for r,m,i,j,kk,l in k[:2000]:
        h=r+2**m*random.getrandbits(200); B=82+288*h; c=8*B+2
        assert it(B,i)==it(c,j) and it(9*B-1,kk)==it(9*c-1,l)
