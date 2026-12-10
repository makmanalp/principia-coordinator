#!/usr/bin/env python3
"""Exact replay of a relative affine cover for one callback row.  Usage: python3 check_rel.py cover213.tsv
Row (g;d,D): parents B = 2^d u, u odd, B = 1 mod 9, 3^D u = 1 + 2^g v, v odd; this is one class B = r mod m.
Checked: the rows k = k0 + M t partition k >= 0, and in each row the two words lead from u and from v to the
same affine form in t, every letter valid for all t >= 0:
 H x->x/2 (x even)   O x->(3x+1)/2 (x odd)   D x->2x   I x->(2x-1)/3 (x = 2 mod 3)
 G c->9c-1 and R 9c-1->c, where for all t the parent c lies in one allowed class (header line),
 or in the target class with c < B for all t."""
import sys
from math import gcd
from fractions import Fraction as Fr
PROF={'213':(2,1,3),'214':(2,1,4),'224':(2,2,4),'225':(2,2,5),'235':(2,3,5),'303':(3,0,3),'313':(3,1,3),'314':(3,1,4),'325':(3,2,5)}
def prof_class(g,d,D):
    m=9*2**(d+g+1)
    rs=[B for B in range(1,m+1) if B%9==1 and B%2**d==0 and (B>>d)%2==1 and (3**D*(B>>d)-1)%2**g==0 and ((3**D*(B>>d)-1)>>g)%2==1]
    assert len(rs)==1; return rs[0]%m,m
CLS={n:prof_class(*p) for n,p in PROF.items()}
def T(n): return n//2 if n%2==0 else (3*n+1)//2
LOWN={28:'225',82:'314'}; LOW=[{'225':28,'314':82}[x] for x in sys.argv[2].split(',')] if len(sys.argv)>2 else []  # charged rows allowed below B/152 (argv[2]); none by default
lines=open(sys.argv[1]).read().split('\n')
h=lines[0].split(); target=h[2]; allowed=h[4].split(','); assert target not in allowed
g_,d_,D_=PROF[target]; r_,m_=CLS[target]
def replay(a,s,word,B0,Bs,G):
    for L in word:
        assert a>0 and s>0
        if L=='H': assert a%2==0 and s%2==0; a,s=a//2,s//2
        elif L=='O': assert a%2==1 and s%2==0; a,s=(3*a+1)//2,3*s//2
        elif L=='D': a,s=2*a,2*s
        elif L=='I': assert a%3==2 and s%3==0; a,s=(2*a-1)//3,2*s//3
        else:
            if L=='R': assert a%9==8 and s%9==0; c,cs=(a+1)//9,s//9; nxt=(c,cs)
            else: assert L=='G'; c,cs=a,s; nxt=(9*a-1,9*s)
            nm=[n for n in allowed if c%CLS[n][1]==CLS[n][0] and cs%CLS[n][1]==0]
            if not nm:
                nm=[LOWN[c%288]+'low'] if (c%288 in LOW and cs%288==0 and 152*c<B0 and 152*cs<=Bs) else None
                if not nm:
                    assert c%m_==r_ and cs%m_==0 and c<B0 and cs<=Bs,('bad gate',c,cs); nm=['own']
            G.append((nm[0],max(Fr(c,B0),Fr(cs,Bs)))); a,s=nxt
    return a,s
cells=[];G=[];ops=0
for line in lines[2:]:
    if not line.strip(): continue
    k0,M,wu,wv=line.split(); k0=int(k0); M=int(M); wu=wu.strip('-'); wv=wv.strip('-')
    assert 0<=k0<M
    B0,Bs=r_+m_*k0,m_*M; u0,us=B0>>d_,Bs>>d_; v0,vs=(3**D_*u0-1)>>g_,(3**D_*us)>>g_
    assert u0<<d_==B0 and us<<d_==Bs and 3**D_*u0==1+2**g_*v0 and 3**D_*us==2**g_*vs
    assert replay(u0,us,wu,B0,Bs,G)==replay(v0,vs,wv,B0,Bs,G),(k0,M)
    for t in range(3):   # integer spot check: each letter is an edge n ~ T(n) or a gate edge c ~ 9c-1
        for x,w in ((u0+us*t,wu),(v0+vs*t,wv)):
            for L in w:
                y={'H':T(x),'O':T(x),'D':2*x,'I':(2*x-1)//3,'G':9*x-1,'R':(x+1)//9}[L]
                assert (L in 'HOG') or (L in 'DI' and T(y)==x) or (L=='R' and 9*y-1==x)
                x=y
    cells.append((k0,M)); ops+=len(wu)+len(wv)
assert sum(Fr(1,M) for _,M in cells)==1
for i in range(len(cells)):
    for j in range(i):
        assert (cells[i][0]-cells[j][0])%gcd(cells[i][1],cells[j][1])!=0
use={};mx={}
for n,r in G: use[n]=use.get(n,0)+1; mx[n]=max(mx.get(n,0),r)
L=1
for _,M in cells: L=L*M//gcd(L,M)
print('OK target %s (class %d mod %d) from %s: %d progressions partition k>=0, lcm of moduli %d, %d letters, %d gates'%(target,r_,m_,allowed,len(cells),L,ops,len(G)))
print('gate uses',use); print('max c/B',{n:float(r) for n,r in mx.items()})

from collections import defaultdict
th=Fr(1,152); st=defaultdict(lambda:[0,0,0])
for n,r in G:
    s=st[n]; s[0]+=1; s[1]+= r>=th; s[2]+= r>=1
print('row: gates, with c/B>=1/152, with c/B>=1'); 
for n,s in sorted(st.items()): print(' ',n,s, 'max',mx[n], 'min',min(r for m,r in G if m==n))
