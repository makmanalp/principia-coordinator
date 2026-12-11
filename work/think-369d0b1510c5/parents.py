# Exact-integer replay: which paperRequests rays contain the landed -8 lower-arm parents,
# and does the source survive (drops n (Nat.size n) n = false)?
import sys, re
from math import gcd
sys.path.insert(0,'../audit-R3')
from decode import load
L='<scratch>/mh/'
rays=load(L+'TriplingMersenneSupport.lean')
assert len(rays)==18822 and rays[17311]==(4358143,2985984,34865146,23887872)
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def drops(n):
    x=n
    for i in range(n.bit_length()+1):
        if 0<x<n: return i
        x=T(x)
    return None
def sparse(c):
    out=[]
    if c%144!=10: return out
    for i,(n0,s,p0,P) in enumerate(rays):
        if P>0 and p0<=c and (c-p0)%P==0:
            n=n0+s*((c-p0)//P); out.append((i,n,drops(n)))
    return out
def num(name,src):
    return int(re.search(r'def '+name+r' : ℕ := (\d+)',src).group(1))
cr=open(L+'MinusEightCrossedLowerArm.lean').read(); th=open(L+'MinusEightTwoHopLowerArm.lean').read()
fam={}
# crossed: B=b0+16*3^159*m, need 3^163 | B+8 ; b0+8=6*3^159 -> 6+16m = 0 mod 81
b0,b2=num('b0',cr),num('b2',cr); assert b0+8==6*3**159
m0=(-6*pow(16,-1,81))%81; fam['crossed.parent (3^163)']=(b2+2**255*m0, 2**255*81)
b0,b1,b2=num('b0',th),num('b1',th),num('b2',th); assert b0+8==2*3**98
M=3**12; m0=(-2*pow(16,-1,M))%M
fam['twohop.parent1 (3^110)']=(b1+2**103*3**35*m0, 2**103*3**35*M)
fam['twohop.parent2 (3^110)']=(b2+2**158*m0, 2**158*M)
for name,(c0,C) in fam.items():
    print('==',name,'c0 bits',c0.bit_length(),'c0%144',c0%144)
    hits=[]
    for i,(n0,s,p0,P) in enumerate(rays):
        if P==0: continue
        g=gcd(C,P)
        if (p0-c0)%g==0:
            hits.append((i,rays[i],'all j' if C%P==0 else 'subclass mod %d'%(P//g)))
    print(' rays meeting the class:',hits)
    for j in list(range(0,40))+[10**6+7, 3**50+1, 2**300+12345]:
        r=sparse(c0+C*j)
        if j<6 or j>=40 or any(d is None for _,_,d in r):
            print('  j=%d: '%j if j<40 else '  j big: ', [(i,n.bit_length(),d) for i,n,d in r])
