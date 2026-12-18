#!/usr/bin/env python3
"""Census on actual long-ascent members (family F of n-3b6c096405: the least odd w of each cell, w = 17*2^-h mod 243).
For each (h,w): does the peak x = 3^E w - 1 coalesce at equal clock with a sibling peak x_d = 3^(E-d) w - 1, d in D,
within CAP steps and before either orbit is <= 2?  Then Step(B) follows from `interval` (K*U_d <= B) and Prop. 2.
usage: census.py HMIN HMAX MEMBERS CAP"""
import sys
HMIN,HMAX,MEM,CAP=map(int,sys.argv[1:5]); D=(21,22,23,24)
def T(n): return n>>1 if n&1==0 else (3*n+1)>>1
def first_merge(x,y,cap):
    for t in range(1,cap+1):
        x=T(x); y=T(y)
        if x==y: return t if x>2 else None
        if y<=2: return None
    return None
tot=0; hit21=0; hitany=0; uni=0; ts=[]
for h in range(HMIN,HMAX+1):
    E=h+2; w0=(17*pow(2,-h,243))%243
    if w0%2==0: w0+=243
    for m in range(MEM):
        w=w0+486*m; tot+=1
        x=3**E*w-1; got=False
        for d in D:
            t=first_merge(x,3**(E-d)*w-1,CAP)
            if t is not None:
                if d==21: hit21+=1; ts.append(t)
                if not got: hitany+=1; got=True
ts.sort()
print(f"h={HMIN}..{HMAX}, {MEM} least w per cell: {tot} members; equal-clock merge with sibling 21 within {CAP}: {hit21} ({hit21/tot:.3f}); with some sibling 21..24: {hitany} ({hitany/tot:.3f})")
if ts: print("merge clocks (delta=21): min",ts[0],"median",ts[len(ts)//2],"max",ts[-1])
