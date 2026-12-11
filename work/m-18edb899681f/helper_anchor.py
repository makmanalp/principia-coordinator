# Helper-anchor search: for a fixed-clock helper cell around a 2-adic anchor h0, the helper c(h)=lam*h+mu
# has a rational anchor c0=c(h0) whose orbit must merge with B0's and 9c0-1's with 9B0-1's, with equal slope data.
from fractions import Fraction as F
import math,sys
def T(x):
    p,q=x.numerator,x.denominator   # q odd
    return x/2 if p%2==0 else (3*x+1)/2
def to_cycle(x,cap=2000):
    seen={}; n=o=0; path=[]
    while x not in seen and n<cap:
        seen[x]=(n,o); path.append(x)
        if x.numerator%2: o+=1
        x=T(x); n+=1
    if x not in seen: return None
    n0,o0=seen[x]; cyc=path[n0:]
    rep=min(cyc); # canonical cycle point
    k=path.index(rep,n0); # steps to rep
    nn,oo=seen[rep]
    return rep,nn,oo,len(cyc),sum(1 for y in cyc if y.numerator%2)
def pair_data(B0,c0):
    a=to_cycle(F(B0)); b=to_cycle(F(9*B0-1)); A=to_cycle(c0); Bb=to_cycle(9*c0-1)
    if not(a and b and A and Bb) or A[0]!=a[0] or Bb[0]!=b[0]: return None
    L1,o1=a[3],a[4]; L2,o2=b[3],b[4]
    n1,s1=A[1]-a[1],A[2]-a[2]; n2,s2=Bb[1]-b[1],Bb[2]-b[2]
    # solve n1+m*L1=n2+m2*L2, s1+m*o1=s2+m2*o2
    det=-L1*o2+L2*o1
    # m*L1 - m2*L2 = n2-n1 ; m*o1 - m2*o2 = s2-s1
    rhs1,rhs2=n2-n1,s2-s1
    dm=(rhs1*(-o2)-(-L2)*rhs2); dm2=(L1*rhs2-o1*rhs1)
    if det==0 or dm%det or dm2%det: return None
    m,m2=dm//det,dm2//det
    n,s=n1+m*L1,s1+m*o1
    return n,s
for label,h0 in (('h=-1',F(-1)),('h=-2/3',F(-2,3))):
    B0=82+288*h0
    print('==',label,'B0',B0,'cycle(B0)',to_cycle(F(B0))[0],'cycle(9B0-1)',to_cycle(F(9*B0-1))[0])
    best={}
    for d in (0,1,2):
        for p in range(-60000,0):
            if p%3==0 and d>0: continue
            c0=F(p,3**d)
            r=pair_data(B0,c0)
            if not r: continue
            n,s=r
            if (n,s)==(0,0): continue
            # helper type by 2-adic germ
            def germ(mod,res): return (c0.numerator*pow(c0.denominator,-1,mod)-res)%mod==0
            typ='comp5' if germ(256,2098%256) else 'own1' if germ(64,82%64) else 'row314other' if germ(32,82%32) else 'row244' if germ(32,244%32) else 'other'
            lr=n-s*math.log2(3)
            if typ not in best or lr<best[typ][0]: best[typ]=(lr,c0,n,s)
    for t,v in sorted(best.items()): print('  best',t,'log2(c/B)=%.3f'%v[0],'c0=',v[1],'(n,s)=',v[2:])
