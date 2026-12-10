#!/usr/bin/env python3
"""Row (3;1,3) u side, fiber over the 2-adic point u2=-13/9 (k = -34/81 mod 2^n, n large),
ternary drill-down k mod 3^m. Exhaustive reach inside slope cap smax*M.
usage: fiber.py WORKDIR n smax mmax limit"""
import sys
sys.path.insert(0,sys.argv[1])
from fork import moves
def closes(u0,M,smax,limit):
    start=(u0,M); seen={start}; st=[(u0,M,"")]
    # BFS by layers for shortest word
    from collections import deque
    dq=deque(st)
    while dq:
        x0,s,w=dq.popleft()
        if x0>0 and 19*x0<u0 and 19*s<=M: return w,True
        for y0,t,l in moves(x0,s,u0,M):
            if t>smax*M or (y0,t) in seen: continue
            seen.add((y0,t)); dq.append((y0,t,w+l))
            if len(seen)>limit: return None,False
    return None,True
n=int(sys.argv[2]); smax=int(sys.argv[3]); mmax=int(sys.argv[4]); limit=int(sys.argv[5])
Mk=1<<n; kstar=(-34*pow(81,-1,Mk))%Mk
openc=[0]  # residues of k mod 3^m
for m in range(0,mmax+1):
    T=3**m; nxt=[]; closed=0; inex=0; ex=[]
    for r in openc:
        # k = kstar mod 2^n, k = r mod 3^m
        k=(kstar*T*pow(T,-1,Mk) + r*Mk*pow(Mk,-1,T))%(Mk*T) if m else kstar
        u0=59+144*k; M=144*Mk*T
        w,exh=closes(u0,M,smax,limit)
        if w is None:
            nxt.append(r); inex+= (not exh)
        else:
            closed+=1
            if len(ex)<4: ex.append((r,w))
    print(f"m={m} tested={len(openc)} closed={closed} open={len(nxt)} (not exhausted {inex}) open measure={len(nxt)/T:.4f} ex={ex}",flush=True)
    if m==mmax:
        print("open residues mod 3^m:",nxt[:60])
    openc=[r+j*T for r in nxt for j in range(3)]
