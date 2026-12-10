#!/usr/bin/env python3
"""partial_check.py TARGET ALLOWED PREFIX : exact check of an unfinished search state (PREFIX.ck found cells, last LEVEL of PREFIX.open).
Asserts: found cells + open cells partition k>=0 (pairwise disjoint, densities sum to 1); every found cell's two words replay
to the same affine form with all letters valid for all t (check_rel2 rules: gates in ALLOWED rows, or own row with c<B);
plus concrete-integer walk on 30 random t per cell."""
import sys, random
from math import gcd
from fractions import Fraction as Fr
from classify import CL, PR
tgt=sys.argv[1]; allowed=sys.argv[2].split(','); P=sys.argv[3]; assert tgt not in allowed
g,d,D=PR[tgt]; r,m=CL[tgt]
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def replay(a,s,w,B0,Bs,G):
    for L in w:
        assert a>0 and s>0
        if L=='H': assert a%2==0 and s%2==0; a,s=a//2,s//2
        elif L=='O': assert a%2==1 and s%2==0; a,s=(3*a+1)//2,3*s//2
        elif L=='D': a,s=2*a,2*s
        elif L=='I': assert a%3==2 and s%3==0; a,s=(2*a-1)//3,2*s//3
        else:
            if L=='R': assert a%9==8 and s%9==0; c,cs=(a+1)//9,s//9; nxt=(c,cs)
            else: assert L=='G'; c,cs=a,s; nxt=(9*a-1,9*s)
            nm=[n for n in allowed if c%CL[n][1]==CL[n][0] and cs%CL[n][1]==0]
            if not nm:
                assert c%m==r and cs%m==0 and c<B0 and cs<=Bs,('bad gate',c,cs); nm=['own']
            G.append((nm[0],max(Fr(c,B0),Fr(cs,Bs)))); a,s=nxt
    return a,s
def walk(x,w,B):
    for c in w:
        if c in 'HO': assert (x%2==0)==(c=='H'); x=T(x)
        elif c=='D': x=2*x
        elif c=='I': assert x%3==2; x=(2*x-1)//3; assert x%2==1
        else:
            if c=='G': p=x; x=9*x-1
            else: assert x%9==8; p=(x+1)//9; x=p
            assert p%9==1 and p>0 and (any(p%CL[a][1]==CL[a][0] for a in allowed) or (p%m==r and p<B)),(p,B)
    return x
found=[]; G=[]; random.seed(2)
for l in open(P+'.ck'):
    k0,M,wu,wv=l.split(); k0=int(k0); M=int(M); wu=wu.strip('-'); wv=wv.strip('-'); assert 0<=k0<M
    B0,Bs=r+m*k0,m*M; u0,us=B0>>d,Bs>>d; v0,vs=(3**D*u0-1)>>g,(3**D*us)>>g
    assert u0<<d==B0 and us<<d==Bs and 3**D*u0==1+2**g*v0 and 3**D*us==2**g*vs
    assert replay(u0,us,wu,B0,Bs,G)==replay(v0,vs,wv,B0,Bs,G),(k0,M)
    for _ in range(30):
        t=random.randrange(10**random.randrange(1,10)); B=B0+Bs*t; u=B>>d; v=(3**D*u-1)>>g
        assert u%2==1 and v%2==1 and walk(u,wu,B)==walk(v,wv,B)
    found.append((k0,M))
op=[]
for l in open(P+'.open'):
    if l.startswith('LEVEL'): lev=int(l.split()[1]); op=[]
    elif l.strip(): op.append(tuple(map(int,l.split())))
cells=found+op
assert sum(Fr(1,M) for _,M in cells)==1
for i in range(len(cells)):
    for j in range(i): assert (cells[i][0]-cells[j][0])%gcd(cells[i][1],cells[j][1])!=0
mx={}; use={}
for n,q in G: mx[n]=max(mx.get(n,0),q); use[n]=use.get(n,0)+1
print('OK partial state %s: target %s from %s, level %d: %d verified cells, density %s (%.6f); %d open cells, density %.6f'%(P,tgt,allowed,lev,len(found),sum(Fr(1,M) for _,M in found),float(sum(Fr(1,M) for _,M in found)),len(op),float(sum(Fr(1,M) for _,M in op))))
print('gate uses',use,'max c/B',{n:float(q) for n,q in mx.items()},'max open modulus',max([M for _,M in op],default=0))
