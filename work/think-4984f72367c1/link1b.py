# First-link test. Callers/helpers: h=127+288t, v=9t+4=(h+1)/32, t in Floor balls (tau mod 3^m).
# Helper family c(h): h'+1 = (h'_0+1) + lam (h+1), lam=2^n/3^s<1; anchor c10=82+288h'_0 in Z[1/3], c10 = 818 mod 1024.
import json,sys
from fractions import Fraction as F
D=json.load(open('<repo>/work/footprints/donors.json'))
def v2(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e
balls=set()
for S,C in D['Foot']:
    a,b=v2(S,2),v2(S,3)
    if a>14:
        continue
    if (C-65170)%(1<<a): continue
    if b<=2:
        if (C-65170)%(3**b)==0: balls.add((0,0))
        continue
    if (C-65170)%9: continue
    M=3**(b-2); balls.add((((C-65170)//9)*pow(16384,-1,M)%M,b-2))
balls=sorted(balls,key=lambda x:x[1]); print('floor t-balls (tau,m):',balls)
# sanity: -4/9 anchor: t=-4/9 not 3-integral; check h=-1 cylinder members: h=2^k u-1 => t=(h-127)/288
def T(x): return x/2 if x.numerator%2==0 else (3*x+1)/2
def path(x,target,cap=400):
    n=o=0
    while x!=target and n<cap:
        if x.numerator%2: o+=1
        x=T(x); n+=1
    return (n,o) if x==target else None
found=[]; tested=0
def test(tau,m,nu,mm,s,typ,sub=None):
    """helpers mapping caller class v=9tau+4 mod 3^(s+mm+2) into target ball nu (mod 3^mm in t). returns list"""
    global tested
    res=[]
    Mod=3**(s+mm+2); v=(9*tau+4)%Mod; vt=9*nu+4
    E=5
    while True:
        E+=1
        n=E-10+s if typ=='c' else E-12+s
        if n>=0 and 2**n>=3**s: break
        r=(pow(2,n,Mod)*v-3**s*vt)%Mod      # w = r mod Mod, w=3^(s-2)(|c10|-206)/1024 >0
        # bound: |x10|<=2^E
        w=r
        while True:
            num=1024*w; den=3**(s-2) if s>=2 else 1
            c10=-(F(num,den)+206) if s>=2 else None
            if c10 is None: break
            x10=c10 if typ=='c' else 9*c10-1
            if abs(x10)>2**E: break
            tested+=1
            p=path(x10,F(-1))
            if p and p[0]-p[1]==E:
                res.append((typ,s,E,n,c10,p))
            w+=Mod
    return res
whole=0
for tau,m in balls:
    for nu,mm in balls:
        for s in range(2,13):
            if m>=mm+s:
                whole+=1
                for typ in ('c','9c-1'):
                    r=test(tau,m,nu,mm,s,typ)
                    for x in r: print('WHOLE-BALL HELPER',(tau,m),'->',(nu,mm),x); found.append(x)
print('whole-ball combos tested',whole,'candidates simulated',tested,'found',len(found))
# sub-ball coverage of each caller ball for s<=SM
SM=int(sys.argv[1]) if len(sys.argv)>1 else 7
import itertools
for tau,m in balls:
    for s in range(3,SM+1):
        cov=F(0); nfound=0; ex=None
        for nu,mm in balls:
            depth=mm+s-m
            if depth<=0: continue
            if depth>9: continue   # cap enumeration (3^9 sub-balls)
            for i in range(3**depth):
                t=tau+i*3**m
                for typ in ('c','9c-1'):
                    r=test(t,mm+s,nu,mm,s,typ)
                    if r: nfound+=1; cov+=F(1,3**depth); ex=ex or (t,mm+s,nu,mm,r[0])
        print('ball',(tau,m),'s',s,'sub-ball helpers',nfound,'covered fraction<=',float(cov),ex,flush=True)
print('simulated',tested)
