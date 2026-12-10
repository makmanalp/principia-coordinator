#!/usr/bin/env python3
"""Exact replay of the gSafe leaf semantics (TriplingTowerForkRoute.stepForm/follow/finish,
TriplingChargedClassRank.pay) for row (3;1,3), u side, F=2, den=38. Integers only."""
import sys, heapq
from math import gcd
from collections import Counter
BANNED=[(9216,4672),(4608,2368),(4608,3520),
 (4,1),(8192,2031),(262144,194543),(4782969,1),(4782969,4782952),(1099511627776,1099511627759),
 (1099511627776,1099511627768),(1099511627776,1099511627775),(1099511627776,0),(72,55),(128,0),
 (16,9),(16,3),(32,6),(32,2),(64,4),(64,44),(128,88),(128,72),(256,144),(256,48),(512,96),(512,32),
 (1024,64),(1024,704),(1024,192)]
F=2; DEN=38
def permit(x):
    a,s=x
    return all((a-r)%gcd(s,m)!=0 for m,r in BANNED)
def step(x,op,Ab,Sb):
    a,s=x
    if op==0: return (2*a,2*s)
    if op==1: return (a//2,s//2) if a%2==0 and s%2==0 else None
    if op==2: return ((3*a+1)//2,3*s//2) if a%2==1 and s%2==0 else None
    if op==3: return ((2*a-1)//3,2*s//3) if a%3==2 and s%3==0 else None
    if op==4:
        return (9*a-1,9*s) if a%9==1 and s%9==0 and a<Ab and s<=Sb and permit(x) else None
    if op==5:
        if a%81==8 and s%81==0:
            y=((a+1)//9,s//9)
            if y[0]<Ab and y[1]<=Sb and permit(y): return y
        return None
def fin(x,Ab,Sb): return x[0]>0 and DEN*x[0]<Ab and DEN*x[1]<=Sb
def forward(a,s):
    Ab,Sb=F*a,F*s; x=(a,s); w=""
    while True:
        if fin(x,Ab,Sb): return w
        y=step(x,1,Ab,Sb); c="H"
        if y is None: y=step(x,2,Ab,Sb); c="O"
        if y is None: return None
        x=y; w+=c
L="DHOIGR"
def search(a,s,cap=4000,start=None,Ab=None,Sb=None,gates=True,maxslope=64):
    """best-first plain-word search from form start (default (a,s)) under budget of (a,s)."""
    if Ab is None: Ab,Sb=F*a,F*s
    x0=start or (a,s)
    seen={x0}; pq=[(x0[1],0,x0,"")]; n=0; cnt=0
    while pq and n<cap:
        _,_,x,w=heapq.heappop(pq); n+=1
        if fin(x,Ab,Sb): return w
        for op in range(6 if gates else 4):
            y=step(x,op,Ab,Sb)
            if y is None or y in seen: continue
            if y[1]>maxslope*s: continue
            seen.add(y); cnt+=1
            heapq.heappush(pq,(y[1],cnt,y,w+L[op]))
    return None
def reach(a,s,cap,gates=True,maxslope=64):
    Ab,Sb=F*a,F*s
    x0=(a,s); seen={x0:""}; pq=[(x0[1],0,x0)]; n=0; cnt=0
    while pq and n<cap:
        _,_,x=heapq.heappop(pq); n+=1
        for op in range(6 if gates else 4):
            y=step(x,op,Ab,Sb)
            if y is None or y in seen or y[1]>maxslope*s: continue
            seen[y]=seen[x]+L[op]; cnt+=1; heapq.heappush(pq,(y[1],cnt,y))
    return seen
def leaf(a,s,cap=4000,forkdepth=2,gates=True):
    w=search(a,s,cap,gates=gates)
    if w is not None: return ("word",w)
    if forkdepth==0: return None
    Ab,Sb=F*a,F*s
    R=reach(a,s,cap//4,gates=gates)
    cands=sorted((x for x in R if x[0]%2==1 and x[1]%2==0),key=lambda x:x[1])[:12]
    for x in cands:
        lo=((x[0]-1)//2,x[1]//2); hi=(2*x[0]+1,2*x[1])
        wa=search(a,s,cap//4,start=lo,gates=gates)
        if wa is None: continue
        wb=search(a,s,cap//4,start=hi,gates=gates)
        if wb is None: continue
        return ("fork",R[x],wa,wb)
    return None
def h_of(u):
    v=(27*u-1)//8; h=0; t=v+1
    while t%2==0: t//=2; h+=1
    return h
if __name__=="__main__":
    n=int(sys.argv[1]); mode=sys.argv[2]
    s=144<<n; openc=[]
    for j in range(1<<n):
        a=59+144*j
        if mode=="fwd": ok=forward(a,s) is not None
        elif mode=="nog": ok=leaf(a,s,int(sys.argv[3]),0,gates=False) is not None
        else: ok=leaf(a,s,int(sys.argv[3]),int(sys.argv[4])) is not None
        if not ok: openc.append(j)
    c=Counter(min(h_of(59+144*j),n+1) for j in openc)
    print(n,mode,"open",len(openc),"of",1<<n,sorted(c.items()))
    open(f"open_{n}_{mode}.txt","w").write("\n".join(map(str,openc)))
