#!/usr/bin/env python3
# Test eq (2) x_i < 2^{U+1+H-h_i-p} g/Lambda on p=1 cycles of 3x+d (d=1 has none). Ratio >1 means (2) fails in that world; d-dependence of C is the 3x+1-specific input.
import math
from a_blocks import Hq
from a_worlds import cycles,gaps
for d in (5,7,11,13,19,23):
    for cyc in cycles(d,5000):
        w=gaps(cyc,d); K=len(w)
        if K<2 or len(set(w))<2: continue
        H,q=Hq(w,1); g=K; N=sum(w); Lam=N*math.log(2)-K*math.log(3)
        if Lam<=0: continue
        a=sum(w)/g; h=[0.0]
        for b in w: h.append(h[-1]+b-a)
        h=h[:g]; m=min(h); h=[t-m for t in h]; Hf=max(h)
        # start x_i of block i = cyc[i] (rotation of cycle matches gaps order)
        r=max(cyc[i]/(2**(0+1+Hf-h[i]-1)*g/Lam) for i in range(g))
        print(f"d={d} min={min(cyc)} K={K} max x_i/bound(2)={r:.3f}  {'(2) HOLDS' if r<1 else '(2) FAILS (needs factor d)'}  d={d}")
