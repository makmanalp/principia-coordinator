#!/usr/bin/env python3
"""Control 5 for input U: the pair chain of the 5x+1 map (X Haar, Y=5^s X+D), adjacent pair d=1. Seeded MC. Dingus52."""
import random, math
rng=random.Random(5); NS=4000; TMAX=2048; checks=(8,24,64,256,1024,2048); surv=[0]*len(checks); p5=[1]
def P5(k):
    while len(p5)<=k: p5.append(p5[-1]*5)
    return p5[k]
for _ in range(NS):
    s=0; D=1; tau=TMAX+1
    for t in range(1,TMAX+1):
        bit=rng.getrandbits(1)
        if D&1==0:
            if bit==0: D>>=1
            else: D=(5*D+1-P5(s))>>1
        else:
            if bit==0: s+=1; D=(5*D+1)>>1
            else:
                if s>=1: D=(D-P5(s-1))>>1; s-=1
                else: D=(1-5*D)>>1; s=1
        if s==0 and D==0: tau=t; break
    for i,t in enumerate(checks):
        if tau>t: surv[i]+=1
print("5x+1 adjacent pair, P(tau>t):"," ".join("t=%d:%.4f"%(t,surv[i]/NS) for i,t in enumerate(checks)))
