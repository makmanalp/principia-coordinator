#!/usr/bin/env python3
"""Sorbet101: own port of the pricing/union step of n-ebcc8322d7 (read as data). usage: python3 -I e18_price.py UNPRICED PAID"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import sys
def Tn(x): return (3*x+1)//2 if x%2 else x//2
def run(x,k):
    for _ in range(k): x=Tn(x)
    return x
def pure_class(b,d,D,e):
    t=0
    for i in range(e):
        z=3**i; m=27*z
        c=[t+j*z for j in range(3) if (pow(2,812+d+66*(t+j*z),m)+b-D)%m==0]
        assert len(c)==1; t=c[0]
    return t
def tariff(x):
    if x%288==244:
        if (x-20)%2**41==0: return 60831
        if (x-20)%2**21==0 and (x-20)%2**29: return 2097152000
        return 128000 if x//288%12==9 else 81000
    if x%144==91:
        if (3*x-1)%2**23==0: return 2097152000
        return 122000 if x//144%8==5 else 81000
    if x%288==82:
        k=x//288; v=46+162*k
        if v%2**22==0: return 2097152000
        if v%8==4: return 16384000
        return 384000 if k%4==3 else 243000
    return 2097152000
def address(x): return 224 if x%288==244 else 303 if x%144==91 else 314 if x%288==82 else 0
def union(rows):
    seen=[set() for _ in range(22)]
    for E,t,*_ in sorted(rows):
        if all(t%3**i not in seen[i] for i in range(E+1)): seen[E].add(t)
    return seen
pows=[3**i for i in range(22)]; I=[pow(x,-1,2**44) for x in pows]
raw={}
for line in Path(sys.argv[1]).read_text().splitlines():
    f,e,d,b,n,j,h,_,K,E=map(int,line.split()); assert e>0 and d>=0; raw[f,e,d,b]=(n,j,h,E)
rows=[]; dropped=0
for (f,e,d,b),(n,j,h,E) in raw.items():
    D=pows[e]; x=b*I[e]%2**44; x+=((1-x)*pow(2**44,-1,9)%9)*2**44
    if address(x)==0: continue
    t=pure_class(b,d,D,e)
    phase=[(e+1,t+z*D) for z in range(3)] if (x%288==244 and x//288%4==1) else [(e,t)]
    for depth,tt in phase:
        v=pow(2,66*tt,27*D); X=(1<<812)*v
        Q,rr=divmod((X<<d)+b,D); assert rr==0
        B=X-12; fee=tariff(Q)
        if fee*2**d>=81000*D: continue
        assert 0<Q<B and Q%9==1 and B%1152==244 and fee*Q<81000*B
        lower,upper=(9*Q-1,Q) if f else (Q,9*Q-1)
        L=max(5,h-d)
        assert run(lower,L+d)==run(B,L)
        assert run(upper,n)==run(9*B-1,j)
        rows.append((depth,tt,f,e,d,b,fee,L+d,L,n,j,Q%1152))
seen=union(rows); base=union(r for r in rows if r[3]<=15)
print('unique unpriced',len(raw),Counter(k[1] for k in raw))
print('priced',len(rows),sorted(Counter((r[3],address(r[11])) for r in rows).items()))
print('formulas',len({r[2:6] for r in rows}))
print('ext classes',[(i,len(a)) for i,a in enumerate(seen) if a],sum(len(a) for a in seen))
Dn=lambda s:sum(Fraction(len(a),3**i) for i,a in enumerate(s))
print('base density',Dn(base),'new density',Dn(seen),float(Dn(seen)))
print('old union =754466/14348907?',Dn(base)==Fraction(754466,14348907),'new =61193567/1162261467?',Dn(seen)==Fraction(61193567,1162261467))
new=[r for r in rows if r[3]>15 and address(r[11]) in(224,314)]
print('new 224/314 rows')
for r in sorted(new,key=lambda r:(address(r[11]),r)): print(address(r[11]),r)
# outside old union: each new 224/314 class t mod 3^depth not contained in/containing a base class
def inb(E,t): return any(t%3**i in base[i] for i in range(E+1))
def cont(E,t): return any(((s-t)%3**E==0) for i in range(E+1,len(base)) for s in base[i]) if False else any(s%3**E==t%3**E for i in range(E+1,len(base)) for s in base[i])
print('new 224/314 classes inside old union:',[ (r[0],r[1]) for r in new if inb(r[0],r[1])],
      ' overlapping old (class contains old class):',sum(cont(r[0],r[1]) for r in new))
s=''.join(' '.join(map(str,r))+'\n' for r in sorted(rows)); Path(sys.argv[2]).write_text(s)
print('paid digest',sha256(s.encode()).hexdigest())
tup=sorted(raw_k for raw_k in raw)
print('raw hash',sha256(str(tup).encode()).hexdigest())
print('baseline (e<=15)',len([k for k in tup if k[1]<=15]),sha256(str([k for k in tup if k[1]<=15]).encode()).hexdigest())
print('max clock',max(max(r[7:11]) for r in rows))
