#!/usr/bin/env python3
"""Adaptive split cover: adapt.py row h maxdepth R budget capsec. Splits only open leaves. Progress to stdout."""
import sys, time, signal, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from split import caller, solve, verify
row=sys.argv[1]; h,D,R,budget,cap=map(int,sys.argv[2:7])
t0=time.time()
Ba,Bb=caller(row,h)
openl=[(0,0)]; closed=[]; 
for s in range(D+1):
    nxt=[]
    for (r,_) in openl:
        if time.time()-t0>cap: nxt.append((r,s)); continue
        a,b=Ba+Bb*r,Bb*2**s
        p,n=solve(a,b,(row,h),R,budget,True)
        if p is None: nxt.append((r,s))
        else:
            verify(p); closed.append((s,r,p))
            print(f"CLOSED k={r} mod 2^{s}: "+" | ".join(f"c={c[0]}+{c[1]}k' {cl} ratio={c[1]/b:.3g}" for (_,c,_,cl,_) in p),flush=True)
    dens=sum(2.0**-s2 for (s2,_,_) in closed)
    print(f"DEPTH {s}: closed share {dens:.6f}, open leaves {len(nxt)}: {[r for r,_ in nxt][:40]} t={time.time()-t0:.0f}s",flush=True)
    if not nxt: print(f"WHOLE HEIGHT CLOSED row {row} h {h} at depth {s} with {len(closed)} leaves",flush=True); break
    if s<D: openl=[(r,s) for (r,_) in nxt]+[(r+2**s,s) for (r,_) in nxt]
print("END",flush=True)
