#!/usr/bin/env python3
"""Exhaustive count (all row-0 sources below 2^hib).  For each live row-0 source n: ALL smaller live
row-0 sources y whose orbit (clock i<=2*bits y) meets the orbit of n at clock j<=bits(n).
'inherited' = j - i + bits(y) <= bits(n): then the liveness of y follows from its own first i steps
plus the liveness of n (the rest of y's horizon lies inside n's horizon)."""
import sys
from collections import defaultdict
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
def main(hib):
    seen=defaultdict(list)   # value -> list of (source, clock) (first visit of that source)
    cnt=defaultdict(lambda:[0,0,0,0])
    hi=1<<hib; n=615; top=defaultdict(int); exs={}
    while n<hi:
        L=n.bit_length(); x=n; ok=True; orb=[n]
        for _ in range(L):
            x=T(x)
            if x<n: ok=False;break
            orb.append(x)
        if ok:
            c=cnt[L]; c[0]+=1
            anyr=inh=False; best=None
            for j,v in enumerate(orb):
                for (y,i) in seen.get(v,()):
                    anyr=True
                    if j-i+y.bit_length()<=L:
                        inh=True
                        if best is None: best=(j,i,y)
                if anyr: break    # first meeting value: every source through later values passes here or was listed
            c[1]+=anyr; c[2]+=inh
            if best:
                top[(best[0],best[1])]+=1
                exs.setdefault((best[0],best[1]),(n,best[2]))
            for j,v in enumerate(orb): seen[v].append((n,j))
            for j in range(L+1,2*L+1):
                x=T(x); seen[x].append((n,j))
        n+=576
    for L in sorted(cnt):
        c=cnt[L]
        if c[0]>=1000: print(L,c[:3],"any %.4f%% inherited %.4f%%"%(100*c[1]/c[0],100*c[2]/c[0]))
    print("top (j,i) of inherited relays:",sorted(top.items(),key=lambda kv:-kv[1])[:14])
    for k,_ in sorted(top.items(),key=lambda kv:-kv[1])[:6]: print(k,exs[k])
main(int(sys.argv[1]))
