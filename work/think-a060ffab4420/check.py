"""Replay for the note: progression B = 193834 + 995328 t  (k = 1346 + 6912 t), t >= 0."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from math import gcd
from phys import rays
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def live(x):
    y=x
    for _ in range(x.bit_length()):
        y=T(y)
        if y<x: return False
    return True
assert rays[0]==(615,576,154,144)
# (1) no ray other than ray 0 has a parent in the progression (pure congruence test; ignores u>=0, so a superset test)
bad=[i for i,(sb,ss,pb,ps) in enumerate(rays) if i and (pb-193834)%gcd(ps,995328)==0]
print("(1) rays other than 0 compatible with B=193834 mod 995328:",bad, " of",len(rays))
# (2) meeting, checked pointwise; it is an identity of affine forms since 2^12 | 3981312 and 2^4 | 3779136
assert 3981312%2**12==0 and 3779136%2**4==0
for t in list(range(5000))+[10**40+3,7**90,2**200+1]:
    B=193834+995328*t; n=4*B-1; assert n==775335+3981312*t
    x=n
    for i in range(12):
        x=T(x); assert x>=n
    y=735963+3779136*t; w=y
    for i in range(4): w=T(w)
    assert 0<y<n and w==x
print("(2) T^12(4B-1)=T^4(y), y=735963+3779136t, 0<y<4B-1, T^i(4B-1)>=4B-1 for i<=12: OK")
# (3) live members
L=[t for t in range(300000) if live(4*(193834+995328*t)-1)]
print("(3) request-0-live members with t<300000:",len(L),"first t:",L[:6],"first B:",[193834+995328*t for t in L[:3]])
# (4) climbers: T^14(4B-1) = -1 mod 2^Lc
c,s=4*193834-1,4*995328
for i in range(14):
    c,s=(c//2,s//2) if c%2==0 else ((3*c+1)//2,3*s//2)
print("    T^14 form:",c,"+",s,"t")
for Lc in (40,80,160,320):
    t=(-(c+1)*pow(s,-1,2**Lc))%2**Lc
    B=193834+995328*t
    print("(4) L=%d bits(B)=%d live=%s"%(Lc,B.bit_length(),live(4*B-1)))
