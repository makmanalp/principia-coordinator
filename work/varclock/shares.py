"""Exact shares for the #77 cell (y = 62 mod 216; 2-adically y = 6 mod 8, state (2,-5,0) at clock 2)
and for the node 87/97 cell (y = 38 mod 128, state (1,2,1) at clock 7).
 (a) merged share by clock, split by the last two letters (ending type),
 (b) exact share of regular sub-families: paths confined to states with m<=Mmax, |d|<=Dmax
     (value iteration from below: exact dyadic lower bounds after J rounds).
Stdlib, exact integers / Fractions."""
import sys
sys.path.insert(0,'<repo>/work/varclock')
from relauto import *
from collections import defaultdict
from fractions import Fraction
cell=step(step(step(START,0),1),1)  # y=6 mod 8 <=> prefix EOO, state (1,-4,0) at clock 3
def by_clock(st,D,label,clock0):
    cur={st:1}; merged=0; viaA=0; viaB=0
    print(label)
    for j in range(1,D+1):
        nxt=defaultdict(int); a=b=0
        for s,w in cur.items():
            for bit in (0,1):
                t=step(s,bit)
                if t==MERGE:
                    # s is (1,1,sw); which predecessor? we tag masses instead: see below
                    pass
                nxt[t]+=w
        newm=nxt.pop(MERGE,0)
        merged=merged*2+newm; cur=nxt
        if j in (2,4,6,8,10,12,16,20,24,28,32) or j==D:
            print(f"  clock {clock0+j:3d}: merged classes {merged} of 2^{j}  = {merged/2**j:.6f}")
    return Fraction(merged,2**D)
by_clock((1,2,1),30,"node 87/97 cell (state (1,2,1) at clock 7)",7)
by_clock(cell,32,"#77 cell (state (1,-4,0) at clock 3)",3)
def confined(st,Mmax,Dmax,J):
    ok=lambda s: s[0]<=Mmax and abs(s[1])<=Dmax
    seen={st}; order=[st]; i=0
    while i<len(order):
        s=order[i]; i+=1
        for b in (0,1):
            t=step(s,b)
            if t!=MERGE and ok(t) and t not in seen: seen.add(t); order.append(t)
    # mass propagation J rounds (exact integers over 2^J)
    cur={st:1}; merged=0
    for j in range(J):
        nxt=defaultdict(int)
        for s,w in cur.items():
            for b in (0,1):
                t=step(s,b)
                if t==MERGE or t in seen: nxt[t]+=w
        merged=merged*2+nxt.pop(MERGE,0); cur=nxt
    alive=sum(cur.values())
    return len(order),merged/2**J,(merged+alive)/2**J
print("regular sub-families (paths confined to m<=Mmax,|d|<=Dmax): states, share lower bound after 400 rounds, upper bound")
for name,st in (("node cell",(1,2,1)),("#77 cell",cell)):
    for Mmax,Dmax in ((1,2),(2,2),(2,8),(3,32),(4,128),(5,512),(6,2048)):
        n,lo,hi=confined(st,Mmax,Dmax,400)
        print(f"  {name}: m<={Mmax} |d|<={Dmax}: {n:5d} states  share in [{lo:.6f},{hi:.6f}]",flush=True)
