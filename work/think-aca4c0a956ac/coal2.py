from fractions import Fraction
import random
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
def dens(r0,m0,MMAX,keep=None):
    tot=Fraction(0); stack=[(r0,m0)]; lev={}
    while stack:
        r,m=stack.pop()
        B0=82+288*r; Bs=288*2**m
        ox=orbit(9*Bs,9*B0-1); oy=orbit(9*Bs,9*B0+1)
        sx={f:i for i,f in enumerate(ox)}
        hit=[(sx[f],j) for j,f in enumerate(oy) if f in sx]
        if hit:
            tot+=Fraction(2**m0,2**m); lev[m]=lev.get(m,0)+1
            if keep is not None: keep.append((r,m)+min(hit))
        elif m<MMAX: stack+=[(r,m+1),(r+2**m,m+1)]
    return tot,lev
random.seed(3)
for r0,m0 in ((0,1),(1,2),(3,3),(7,3)):
    k=[]
    t,lev=dens(r0,m0,20,k)
    print("h=%d mod %d: share %.5f (%s) cells/level %s"%(r0,2**m0,float(t),t,sorted(lev.items())))
    print("   coarsest:",sorted(k,key=lambda z:z[1])[:8])
    for r,m,i,j in k[:3000]:
        h=r+2**m*random.getrandbits(200); B=82+288*h
        assert it(9*B-1,i)==it(9*B+1,j)
# unconditional link for every h = 1 mod 9
for _ in range(20000):
    h=1+9*random.getrandbits(random.choice((4,50,300))); B=82+288*h; c=146+512*h
    assert 9*c==16*B+2 and c%576==82 and it(c,6)==4*it(B,4) and it(9*c-1,4)==9*B+1 and it(B,4)==47+162*h
print("link ok")
