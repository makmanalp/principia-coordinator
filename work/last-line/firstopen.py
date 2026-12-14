#!/usr/bin/env python3
"""Open classes n mod 2^k (4 !| n) of Pair_a(n) at small depth with their relation state v = 3^Dl u + g."""
import sys
a=int(sys.argv[1]); K=int(sys.argv[2])
def T(x): return x//2 if x%2==0 else (3*x+1)//2
for k in range(2,K+1):
    out=[]; nm=0
    for d in range(2**k):
        if d%4==0: continue
        # arms as forms al+3^(a+i) w ; detect merge at any depth <= k
        merged=False; rel=None
        u=1+3**a*d; v=u+1; i=j=0
        for t in range(k):
            if u%2: i+=1
            if v%2: j+=1
            u=T(u); v=T(v)
            if u==v and i==j: merged=True; break
        if merged: nm+=1; continue
        if j>=i: rel=(j-i, v-3**(j-i)*u, 'B=3^%d A%+d'%(j-i, v-3**(j-i)*u))
        else: rel=(i-j, u-3**(i-j)*v, 'A=3^%d B%+d'%(i-j, u-3**(i-j)*v))
        out.append((d,rel[2]))
    print(f"k={k}: merged {nm}, open {len(out)} of {3*2**(k-2)}")
    if k<=4: print("   ", "; ".join(f"n={d}: {r}" for d,r in out))
