#!/usr/bin/env python3
"""Biased random search for short absorbed words of the sibling pair chain from (delta, 3^delta-1).
When c is odd, y-odd (d decreases) is chosen with probability PB.  Prints the shortest words found, as parity words of the original y = x_delta
(the chain swaps roles at d=0; letters are translated back).
usage: shortest.py DELTA NSAMPLES CAP PB SEED"""
import sys, random
DELTA=int(sys.argv[1]); N=int(sys.argv[2]); CAP=int(sys.argv[3]); PB=float(sys.argv[4]); random.seed(int(sys.argv[5]))
p3=[3**i for i in range(CAP+DELTA+5)]
best=[]; hits=0
for s in range(N):
    d,c=DELTA,p3[DELTA]-1; t=0; word=[]; sw=0
    while t<CAP:
        if t==0: odd=0
        elif c&1: odd = 1 if random.random()<PB else 0
        else: odd = random.getrandbits(1)
        word.append(odd ^ ((c&1) if sw else 0)); t+=1   # letter of the ORIGINAL y (roles may have swapped)
        if c&1==0:
            c = (3*c+1-p3[d])>>1 if odd else c>>1
        elif odd:
            if d>=1: c=(c-p3[d-1])>>1; d-=1
            else: c=(1-3*c)>>1; d=1; sw^=1
            if d==0 and c==0:
                hits+=1; best.append((t,''.join(map(str,word)))); break
        else:
            c=(3*c+1)>>1; d+=1
        if d>DELTA+12 or abs(c)>p3[d]*(1<<40): break
best.sort()
print("hits",hits,"of",N)
for t,w in best[:int(sys.argv[6]) if len(sys.argv)>6 else 5]: print(t,w)
