#!/usr/bin/env python3
"""Fate of each integer index n (4 !| n) for Pair_a(n), a=6: do the two arms merge in step before
they reach the cycle {1,2}, and if not, with which exponent gap Dl = (odd steps of arm 2+3^a n) -
(odd steps of arm 1+3^a n) and phase do they sit on the cycle?  Exact integers."""
import sys
from collections import Counter
a=int(sys.argv[1]); LB=int(sys.argv[2])
def T(x): return x//2 if x%2==0 else (3*x+1)//2
res=Counter(); dl=Counter(); Kmin=None; cs=0.0; Ks=[]
for n in range(1,2**LB+1):
    if n%4==0: continue
    u=1+3**a*n; v=u+1; i=j=0; t=0
    while True:
        if u==v and i==j: res['merged in step']+=1; break
        if u in (1,2) and v in (1,2):
            ph='in phase' if u==v else 'out of phase'
            res[f'centre, {ph}, Dl{"=" if i==j else "!="}0']+=1; dl[j-i]+=1
            Ks.append((t,n)); break
        if u%2: i+=1
        if v%2: j+=1
        u=T(u); v=T(v); t+=1
tot=sum(res.values())
print(f"a={a}, n <= 2^{LB}, 4 !| n: {tot} indices")
for k,c in sorted(res.items(), key=lambda kv:-kv[1]): print(f"  {k}: {c} ({c/tot:.4f})")
print("  Dl at arrival (centres):", sorted(dl.items()))
Ks.sort(); print("  smallest centre clocks (K, n):", Ks[:8]); print("  sum 2^-K over centres n<=2^%d: %.3e"%(LB, sum(2.0**-k for k,_ in Ks)))
