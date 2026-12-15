#!/usr/bin/env python3
# scan many worlds d for cycles of length K>=32 (start<LIM) and test the variable-ending hypotheses
import sys
from b_worlds import *
LIM=int(sys.argv[1]); ds=[d for d in range(-401,402,2) if d%3 and d!=1]
tot=0
for d in ds:
    for cyc in cycles(d,LIM):
        K=len(cyc)
        if K<32: continue
        w=gaps(cyc,d); bi=blockinfo(w); q=[t for t in bi if t[1]>=16 and t[0]<=t[1]/16]
        tot+=1
        print(f"d={d} min={min(cyc)} K={K} N={sum(w)} qualifying forms={len(q)}", ("H>q-p fails in %d"%sum(1 for t in q if not t[4]>t[5]) if q else ""))
print("long cycles scanned:",tot)
