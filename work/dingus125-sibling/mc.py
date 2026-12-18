#!/usr/bin/env python3
"""Monte Carlo of the pair chain (chain.py rules) from (1,1) after the forced first step: survival (unmerged)
probability at word lengths b.  usage: mc.py NSAMPLES BMAX SEED"""
import sys, random
N=int(sys.argv[1]); BMAX=int(sys.argv[2]); random.seed(int(sys.argv[3]))
marks=[2,8,12,16,20,26,40,60,100,200,400,800,1600,3200,6400,12800]
marks=[m for m in marks if m<=BMAX]
merged_at=[]
p3=[3**i for i in range(4000)]
for s in range(N):
    d,c=1,1; t=1; m=None
    bits=random.getrandbits(BMAX+1)
    while t<BMAX:
        odd=(bits>>t)&1; t+=1
        if c&1==0:
            c = (3*c+1-p3[d])>>1 if odd else c>>1
        elif odd:
            if d>=1: c=(c-p3[d-1])>>1; d-=1
            else: c=(1-3*c)>>1; d=1
            if d==0 and c==0: m=t; break
        else:
            c=(3*c+1)>>1; d+=1
    merged_at.append(m)
for b in marks:
    k=sum(1 for m in merged_at if m is not None and m<=b)
    print(f"b={b:6d} merged={k/N:.4f} (+-{(k*(N-k))**0.5/N**1.5*2:.4f})")
