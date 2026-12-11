# 3x+d model: among n = 4B-d in the stay-up set X0 (size L), how often do B and 4B-d lie in
# different components?  Compare with 1 - sum s_i^2 (independent draws from the natural shares).
import sys
from math import gcd
d=int(sys.argv[1]); LMAX=int(sys.argv[2])
def T(n): return n>>1 if n%2==0 else (3*n+d)>>1
memo={}
def lab(n):
    path=[]; x=n; seen=set()
    while x not in memo:
        if x in seen:
            c=[x]; z=T(x)
            while z!=x: c.append(z); z=T(z)
            memo[x]=min(c); break
        seen.add(x); path.append(x); x=T(x)
    l=memo[x]
    for p in path: memo[p]=l
    return l
from collections import Counter
for L in range(12,LMAX+1):
    tot=0; diff=0; sh=Counter()
    for n in range((1<<(L-1))|3,1<<L,4):
        if (n+d)%4 or gcd(n,d)!=1: continue
        B=(n+d)//4
        if gcd(B,d)!=1: continue
        x=n; ok=True
        for j in range(L):
            x=T(x)
            if x<n: ok=False; break
        if not ok: continue
        tot+=1; a=lab(B); b=lab(n); sh[b]+=1
        if a!=b: diff+=1
    ind=1-sum((v/tot)**2 for v in sh.values()) if tot else 0
    print(f"d={d} L={L} pairs={tot} different={diff} frac={diff/max(tot,1):.4f} independent-model={ind:.4f}",flush=True)
