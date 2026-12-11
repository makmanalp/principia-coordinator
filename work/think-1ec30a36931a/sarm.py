# Exact-integer checks for the S-priced lower-arm entrance. python3 -I sarm.py <path to TriplingMersenneSupport.lean>
import sys
sys.path.insert(0,'../audit-R3')
from decode import load
rays=load(sys.argv[1]); assert len(rays)==18822
K9=1769481
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def drops(n):
    x=n
    for i in range(n.bit_length()+1):
        if 0<x<n: return True
        x=T(x)
    return False
def inS(c):
    if c%144!=10: return False
    for (n0,s,p0,P) in rays:
        if P>0 and p0<=c and (c-p0)%P==0:
            if not drops(n0+s*((c-p0)//P)): return True
    return False
def V(c): return c if inS(c) else K9*c
def prof(B):
    i=(B-10)//144; t=17+243*i; d=(t&-t).bit_length()-1; return t,d,t>>d
# 1. chain facts on S parents
import random
random.seed(1)
Sp=[B for B in range(10,10+144*60000,144) if inS(B)]
print("S parents with i<60000:",len(Sp))
for B in Sp:
    w=B//2; t,d,q=prof(B)
    assert (8*w-1)%3==0 and T(T(T(8*w-1)))==27*w-1==8*t-2
    x=27*w-1
    for _ in range(d+3): x=T(x)
    assert x==3**(d+2)*q-1
# 2. S-priced lower arms w'=2^(g+2) q-3 -> N_g(q); upper arm top 9t'-1, t'=27*2^(g-1) q-10
tot=0; hit=0; rows=[]; byd={}
def test(B,t,d,q):
    global tot,hit
    for g in range(1,d-3):
        if (pow(2,g-1,9)*q)%9!=1: continue
        w1=(1<<(g+2))*q-3; B1=2*w1
        assert B1%144==10 and B1<B
        x=w1
        for _ in range(g+2): x=T(x)
        assert x==3**g*q-1, (g,q)
        t1,d1,q1=prof(B1); assert t1==27*(1<<(g-1))*q-10
        tot+=1; s=inS(B1); hit+=s
        byd.setdefault(d,[0,0]); byd[d][0]+=1; byd[d][1]+=s
        if s and len(rows)<8: rows.append((B,d,q,g,B1,d1))
for B in Sp:
    t,d,q=prof(B); test(B,t,d,q)
print("small-i S parents: helpers tried",tot,"in S",hit)
# deep parents: t=2^d q random, need t=17 mod 243; take those in S
cnt=0
for d in range(8,60):
    for _ in range(400):
        q=random.randrange(1,1<<20)|1
        if q%3==0: continue
        t=(1<<d)*q
        if t%243!=17: continue
        B=10+144*((t-17)//243)
        if not inS(B): continue
        cnt+=1; test(B,t,d,q)
print("deep S parents sampled",cnt,"helpers tried",tot,"in S",hit)
print("by d (tried, in S):",{d:tuple(v) for d,v in sorted(byd.items())})
for r in rows: print("example B=%d d=%d q=%d g=%d helper B'=%d d'=%d"%r)
