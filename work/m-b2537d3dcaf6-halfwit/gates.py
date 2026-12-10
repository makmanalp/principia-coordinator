import sys
from fractions import Fraction as F
sys.path.insert(0,'.'); sys.path.insert(0,sys.argv[1])
from points import cell
from fork import moves
from collections import deque
def explore(u0,M,smax,limit):
    seen={(u0,M)}; dq=deque([(u0,M)]); gates=set(); minslope=F(1); fin=0
    while dq:
        x0,s=dq.popleft()
        if x0>0 and 19*x0<u0 and 19*s<=M: fin+=1
        sl=F(s,M)
        if sl<minslope: minslope=sl
        for y0,t,l in moves(x0,s,u0,M):
            if l in 'GR': gates.add((l,F(s,M),F(t,M),x0,y0))
            if t>smax*M or (y0,t) in seen: continue
            seen.add((y0,t)); dq.append((y0,t))
            if len(seen)>limit: return seen,gates,minslope,fin,False
    return seen,gates,minslope,fin,True
n,m,limit=map(int,sys.argv[2:5]); u2=F(-13,9)
for a in sys.argv[5:]:
    u3=F(a); prev=None
    for e in (7,10,14,17):
        u0,M=cell(u2,u3,n,m)
        seen,gates,mn,fin,exh=explore(u0,M,1<<e,limit)
        gs=sorted({(l,str(s1),str(s2)) for l,s1,s2,_,_ in gates})
        print(f"u3={u3} smax=2^{e} reach={len(seen)} exh={exh} finishing={fin} gate edges={len(gates)} min slope={float(mn):.4f} (need <{1/19:.4f})",flush=True)
        if gs!=prev: print("   gate slope pairs (letter, from, to):",gs[:40],flush=True)
        prev=gs
        if not exh: break
