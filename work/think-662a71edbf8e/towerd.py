# T in the 3x+d models. Exact integers. usage: towerd.py d [N_seedbound_factor]
import sys
from math import gcd
d=int(sys.argv[1]); assert d%2 and d%3
def T(n): return n//2 if n%2==0 else (3*n+d)//2
memo={}
def cyc(n):
    path=[];x=n;seen={}
    while x not in memo and x not in seen:
        seen[x]=len(path);path.append(x);x=T(x)
        assert len(path)<10**7
    if x in memo:c=memo[x]
    else:c=min(path[seen[x]:])
    for y in path:
        if y<2*10**7: memo[y]=c
    return c
# 1. cycles on coprime part, n < LIM
LIM=int(sys.argv[2]) if len(sys.argv)>2 else 200000
from collections import Counter
cnt=Counter()
for n in range(1,LIM):
    if gcd(n,d)==1: cnt[cyc(n)]+=1
print('d',d,'cycles (min:count) n<%d coprime:'%LIM,sorted(cnt.items()))
def cyclen(c):
    x=c;L=0;o=0
    while True:
        o+=x%2;x=T(x);L+=1
        if x==c:return L,o
for c in cnt: print('  cycle min',c,'steps,odd',cyclen(c))
base=cyc(1)
P=lambda n: cyc(n)==base
# 2. seeds and connectivity of G_d: edges x~2x, x~3x+d on positive n prime to d
seeds=[n for n in range(1,d) if n%2 and gcd(n,d)==1 and ((n-d)%3==0 or ((n-2*d)%3==0 and 2*n<d))]
if d==1: seeds=[1]
# reduce(n): descend to a seed by the induction; returns seed
def reduce(n):
    while True:
        if n%2==0: n//=2
        elif n%3==0: n//=3      # n=3k ~ k via 4n+d = 3(4k)+d, 4n+d ~ n
        elif (n-d)%3==0 and n>d: n=(n-d)//3
        elif (n-2*d)%3==0 and 2*n>d: n=(2*n-d)//3
        else: return n
par={s:s for s in seeds}
def find(x):
    while par[x]!=x: par[x]=par[par[x]];x=par[x]
    return x
import heapq
# upward excursions from each seed: BFS over x->2x,3x+d,4x.. bounded; union seed with reduce(y)
BOUND=max(64*d,4096)
for s in seeds:
    assert reduce(s)==s
    front=[s];seenx={s}
    while front:
        x=front.pop()
        for y in (2*x,3*x+d):
            if y<=BOUND and y not in seenx:
                seenx.add(y);front.append(y)
                r=reduce(y)
                a,b=find(s),find(r)
                if a!=b: par[a]=b
comps=Counter(find(s) for s in seeds)
print('seeds',len(seeds),'components of G_d (excursion bound %d):'%BOUND,len(comps))
if len(comps)>1:
    for r in list(comps)[:10]: print('   comp rep',r,'size',comps[r],'cycle',cyc(r))
# 3. smallest failing jump instances P(y) <-> P(9y+2d)
fails=[];tot=0
for y in range(1,LIM):
    if gcd(y,d)!=1: continue
    tot+=1
    a,b=cyc(y),cyc(9*y+2*d)
    if a!=b: fails.append((y,a,b))
print('T_jump y<%d: %d failing of %d; first:'%(LIM,len(fails),tot),fails[:6])
fb=[f for f in fails if (f[1]==base)!=(f[2]==base)]
print('   failing for P=reaches cycle of 1: %d; first:'%len(fb),fb[:4])
# 4. T_zero: P(n') <-> P(3^g n' - d), first failures per g (n' odd)
for g in range(0,6):
    f=None;nf=0;t=0
    for w in range(1,LIM,2):
        v=3**g*w-d
        if gcd(w,d)!=1 or v<=0: continue
        t+=1
        if cyc(w)!=cyc(v):
            nf+=1
            if f is None:f=(w,cyc(w),v,cyc(v))
    print('T_zero g=%d: %d failing of %d; first (n\',cyc,node,cyc):'%(g,nf,t),f)
# 5. T_dyad: P(3^g n' - d) <-> P(d + c 2^k n'), c in {1,9}: count over small box
nf=0;t=0;f=None
for g in range(0,5):
  for c in (1,9):
    for k in range(1,6):
      for w in range(1,2000,2):
        v=3**g*w-d
        if gcd(w,d)!=1 or v<=0: continue
        t+=1
        u=d+c*2**k*w
        if cyc(u)!=cyc(v):
            nf+=1
            if f is None or v<f[2]: f=(g,c,v,cyc(v),k,w,u,cyc(u))
print('T_dyad box g<5,k<6,n\'<2000: %d failing of %d; smallest node (g,c,node,cyc,k,n\',dyad,cyc):'%(nf,t),f)
