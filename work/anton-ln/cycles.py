#!/usr/bin/env python3 -I
"""Odd-map cycles u -> (3u+q)/2^a (u odd >1; u=1 is a power of two and dropped in the R-world), with d = 2k - s per lap
(k odd steps, s total halvings). d>0: height drops per lap (mass on the cycle dies; the theorem's regime); d=0 balanced (mass sinks forever); d<0 height grows.
usage: cycles.py q [U]"""
import sys
q=int(sys.argv[1]); U=int(sys.argv[2]) if len(sys.argv)>2 else 20000
def T(u):
    z=3*u+q; a=(z&-z).bit_length()-1; return z>>a,a
seen=set(); out=[]
for u0 in range(3,U,2):
    if u0 in seen: continue
    path=[]; pos={}; u=u0
    while u not in pos and u not in seen and u>0 and u<10**15:
        pos[u]=len(path); path.append(u); u,_=T(u)
    if u in pos:
        cyc=path[pos[u]:]; s=sum(T(x)[1] for x in cyc); k=len(cyc)
        out.append((min(cyc),k,s,2*k-s,sorted(cyc)[:6]))
    seen.update(path)
for c in sorted(out): print(f'q={q} cycle min {c[0]} k={c[1]} s={c[2]} d={c[3]} points {c[4]}')
