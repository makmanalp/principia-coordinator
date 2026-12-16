#!/usr/bin/env python3
"""Reference: for odd c prime to 3, |c|<=cmax, reduced (gcd 1) positive cycles with min<=X: full max/min over ALL states (even too)."""
import sys; sys.path.insert(0, __file__.rsplit('/',1)[0])
import ref
from math import gcd
cmax=int(sys.argv[1]); X=int(sys.argv[2]); R=float(sys.argv[3])
def full_states(cyc,c):
    st=[]
    for x in cyc:
        y=3*x+c; st.append(x); st.append(y)
        e=ref.v2(y)
        for j in range(1,e): st.append(y>>j)
    return st
tot=0; small=[]; red_small=0
for c in range(-cmax,cmax+1):
    if c%2==0 or c%3==0: continue
    for cyc in ref.find_cycles(c,X):
        if min(cyc)<=0: continue
        g=0
        for x in cyc: g=gcd(g,x)
        if g!=1: continue
        st=full_states(cyc,c)
        r=max(st)/min(st)
        tot+=1
        d=ref.cycle_data(cyc,c)
        if r<R: small.append((c,len(cyc),d['s'],round(r,3),min(cyc),d['S_num']/d['k']))
print("reduced cycles",tot,"with full ratio <",R,":",len(small))
for s in sorted(small): print(*s)
