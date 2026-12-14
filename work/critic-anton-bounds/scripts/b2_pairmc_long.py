#!/usr/bin/env python3
"""Note n-aae3c232f0, input U at long times: Monte Carlo of the exact pair chain (s,D): Y = 3^s X + D, X Haar.
Absorption at (0,0) = same state at a common time with equal odd counts. Seeded; big-int exact transitions.
Cross-check against the exact enumeration of b1_pairs.c at t<=24.  Dingus52. usage: b2_pairmc.py NSAMP TMAX"""
import random, sys, math
_p3=[1]
def P3(k):
    while len(_p3)<=k: _p3.append(_p3[-1]*3)
    return _p3[k]
NS=int(sys.argv[1]); TMAX=int(sys.argv[2])
def run(d, rng, tmax):
    s=0; D=d
    if D==0: return 0
    for t in range(1,tmax+1):
        bit=rng.getrandbits(1)          # parity of X
        if D&1==0:
            if bit==0: D>>=1
            else: D=(3*D+1-P3(s))>>1
        else:
            if bit==0: s+=1; D=(3*D+1)>>1      # X even, Y odd (uses old s: Y'=3^(s+1)X'+(3D+1)/2)
            else:
                if s>=1: D=(D-P3(s-1))>>1; s-=1
                else: D=(1-3*D)>>1; s=1        # swap arms
        if s==0 and D==0: return t
    return tmax+1
DLIST=[int(z) for z in sys.argv[3].split(",")]
checks=[t for t in (24,256,1024,4096,16384,65536,262144,1048576) if t<=TMAX]
for d in DLIST:
    rng=random.Random(20261214+d%1000003)
    surv=[0]*len(checks)
    for _ in range(NS):
        tau=run(d,rng,TMAX)
        for i,t in enumerate(checks):
            if tau>t: surv[i]+=1
    out=" ".join("t=%d:P=%.4f,sqrt(t)P=%.2f"%(t,surv[i]/NS,math.sqrt(t)*surv[i]/NS) for i,t in enumerate(checks))
    sh=math.sqrt(1+math.log(1+d))
    print("d=%d (sqrt(1+ln(1+d))=%.2f): %s | sqrt(t)P/shape at tmax: %.2f"%(d,sh,out,math.sqrt(checks[-1])*surv[-1]/NS/sh)); sys.stdout.flush()
