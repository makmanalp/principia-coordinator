#!/usr/bin/env python3
"""Exact mass DP: fraction of the cell y=6 mod 8 (as 2-adic set; same for y=62 mod 216)
whose class has merged, T^k(y)=T^k(9y-1), by clock k. Stdlib, exact integers."""
import sys
sys.path.insert(0,'<repo>/work/varclock')
from relauto import *
from collections import defaultdict
K=int(sys.argv[1]) if len(sys.argv)>1 else 40
st=START
for b in (0,1): st=step(st,b)   # y=6 mod 8: E,O ; clock 2
cur={st:1}; merged=0  # masses at depth j are counts / 2^j
for j in range(1,K+1):
    nxt=defaultdict(int)
    for s,w in cur.items():
        for b in (0,1):
            nxt[step(s,b)]+=w
    newm=nxt.pop(MERGE,0)
    merged=merged*2+newm
    cur=nxt
    es=[ (s[0] if s[2]==0 else -s[0]) for s in cur]
    print(f"clock {j+2:3d} (bits of y: {j+3}): states {len(cur):8d} new-merged classes {newm:12d} merged frac {merged/2**j:.6f}  e-range [{min(es)},{max(es)}]",flush=True)
