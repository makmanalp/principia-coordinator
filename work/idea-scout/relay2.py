#!/usr/bin/env python3
"""Per-size share of live row-0 sources n=4B-1 that meet, within their liveness horizon
(clock j<=bits(n)), the orbit of a smaller live row-0 source y (clock i unrestricted / i<=bits(y))."""
import sys
from collections import defaultdict
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
def main(hib):
    seen={}
    cnt=defaultdict(lambda:[0,0,0,0])  # live, meet j<=L, meet j<=L & i<=bits(y), meet j<=L//2
    hi=1<<hib; n=39
    ratio=defaultdict(list)
    while n<hi:
        L=n.bit_length(); x=n; ok=True; orb=[n]
        for _ in range(L):
            x=T(x)
            if x<n: ok=False;break
            orb.append(x)
        if ok:
            c=cnt[L]; c[0]+=1
            hit=None
            for j,v in enumerate(orb):
                s=seen.get(v)
                if s is not None:
                    hit=(s,j);break
            if hit:
                (y,i),j=hit
                c[1]+=1
                if i<=y.bit_length(): c[2]+=1
                if 2*j<=L: c[3]+=1
                if len(ratio[L])<4: ratio[L].append((n,y,j,i))
            # store orbit of n through 2L clocks (so later sources can meet it late in y's orbit)
            for j,v in enumerate(orb):
                if v not in seen: seen[v]=(n,j)
            for j in range(L+1,2*L+1):
                x=T(x)
                if x not in seen: seen[x]=(n,j)
        n+=576
    for L in sorted(cnt):
        c=cnt[L]
        if c[0]>=200: print(L,c, "share %.4f  strict %.4f"%(c[1]/c[0],c[2]/c[0]), ratio[L][:2])
main(int(sys.argv[1]))
