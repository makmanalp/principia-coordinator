#!/usr/bin/env python3
"""Check tail.py's N_t table by brute-force inverse enumeration (small t, small y)."""
import sys
SG=int(sys.argv[1]) if len(sys.argv)>1 else 1
def anc(y):
    h=(y&-y).bit_length()-1; out=[]
    for b in range(0,h+2):
        if (4*y-SG*(1<<b))%3==0: out.append((4*y-SG*(1<<b))//3)
    return out
def cnt(y,t):
    if t==0: return 1 if y%2==1 else 0
    return sum(cnt(x,t-1) for x in anc(y))
# replicate recursion
def Ntab(tmax,hmax):
    prev=[[1] if h==0 else [0] for h in range(hmax+tmax+2)]
    tabs=[prev]
    for t in range(1,tmax+1):
        m=3**t; mp=3**(t-1); hm=hmax+tmax-t+1
        cur=[[0]*m for _ in range(hm+1)]
        for e in range(1,hm+3):
            pw=2**e
            for r in range(m):
                if (pw*r-SG)%3: continue
                i=((pw*r-SG)//3)%mp
                for h in range(max(0,e-2),hm+1):
                    hs=h+2-e
                    if hs<len(prev): cur[h][r]+=prev[hs][i]
        prev=cur; tabs.append(cur)
    return tabs
T=Ntab(5,6)
bad=0
for t in range(1,6):
    for h in range(0,6):
        for v in range(1,60,2):
            y=(1<<h)*v
            if T[t][h][v%3**t]!=cnt(y,t): bad+=1; print('MISMATCH',t,h,v,T[t][h][v%3**t],cnt(y,t))
print('bad',bad)
# bound check against exact p_t on y<=Ysafe  (N=2^14, exact region y<=N*(3/4)^t)
from fractions import Fraction as F
N=1<<14; p={x:F(1,x) for x in range(3,N+1,2)}
for t in range(1,6):
    new={}
    for x,v in p.items():
        z=3*x+SG*(x&-x)
        if z&3: continue
        y=z>>2
        if y&(y-1)==0: continue
        new[y]=new.get(y,0)+v
    p=new; Yt=N*3**t//4**t if SG==1 else N*2**t//3**t
    worst=max(float(v)*y/((5/6 if SG==1 else 3/4)**t*T[t][((y&-y).bit_length()-1)][ (y>>((y&-y).bit_length()-1))%3**t]) for y,v in p.items() if y<=Yt and (y&-y).bit_length()-1<=5)
    print('t',t,'max p*y/bound',worst)
