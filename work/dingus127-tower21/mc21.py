#!/usr/bin/env python3
"""Monte Carlo of the sibling pair chain from state (delta, 3^delta-1) (rules as work/dingus125-sibling/chain.py).
Pair (y,z), z = 3^d y + c; y = x_delta = 3^(E-delta) w - 1 (even: first step forced even), z = x = 3^E w - 1.
Reports the share of random parity words of y absorbed (y,z merged at equal clock) within b steps.
usage: mc21.py DELTA NSAMPLES BMAX SEED [dump]   (dump: print the shortest absorbed word found)"""
import sys, random
DELTA=int(sys.argv[1]); N=int(sys.argv[2]); BMAX=int(sys.argv[3]); random.seed(int(sys.argv[4]))
dump = len(sys.argv)>5
marks=[m for m in [50,100,200,400,800,1600,3200,6400,12800,25600,51200,102400] if m<=BMAX]
p3=[3**i for i in range(BMAX+DELTA+5)]
merged_at=[]; best=None
for s in range(N):
    d,c=DELTA,p3[DELTA]-1; t=0; m=None
    bits=random.getrandbits(BMAX+1) & ~1   # bit 0 = 0: forced even first step
    while t<BMAX:
        odd=(bits>>t)&1; t+=1
        if c&1==0:
            c = (3*c+1-p3[d])>>1 if odd else c>>1
        elif odd:
            if d>=1:
                c=(c-p3[d-1])>>1; d-=1
            else:
                c=(1-3*c)>>1; d=1
            if d==0 and c==0: m=t; break
        else:
            c=(3*c+1)>>1; d+=1
    merged_at.append(m)
    if m is not None and (best is None or m<best[0]): best=(m,bits&((1<<m)-1))
for b in marks:
    k=sum(1 for m in merged_at if m is not None and m<=b)
    print(f"delta={DELTA} b={b:6d} merged={k/N:.4f} (+-{(k*(N-k))**0.5/N**1.5*2:.4f})",flush=True)
if best: print("shortest absorbed word found: t=",best[0], "word(lsb first)=", format(best[1],'0%db'%best[0])[::-1] if dump else "(use dump)")
