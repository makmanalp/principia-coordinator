#!/usr/bin/env python3
"""3x+5 control for Pair_a(n): P(1+3^a n) <-> P(2+3^a n), T5(x) = x/2 | (3x+5)/2. Exact integers."""
import sys
D=5
def T(x): return x//2 if x%2==0 else (3*x+D)//2
def cyc(x):
    seen={}
    t=0
    while x not in seen:
        seen[x]=t; x=T(x); t+=1
    # cycle min
    c=x; m=x
    y=T(x)
    while y!=c:
        m=min(m,y); y=T(y)
    return m
a=int(sys.argv[1]); N=int(sys.argv[2])
fails=[]; cross={}
for n in range(1,N+1):
    y=1+3**a*n
    c1,c2=cyc(y),cyc(y+1)
    if c1!=c2:
        fails.append(n); cross[(c1,c2)]=cross.get((c1,c2),0)+1
print(f"a={a} n<= {N}: pairs with arms in different cycles: {len(fails)} ({len(fails)/N:.4f}); first {fails[:12]}")
print("by (cycle min of arm 1+3^a n, of arm 2+3^a n):", sorted(cross.items(), key=lambda kv:-kv[1])[:12])
f5=[n for n in range(1,N+1) if ((1+3**a*n)%5==0)!=((2+3**a*n)%5==0)]
print("label 5|x: failing n mod 5 classes:", sorted(set(n%5 for n in f5)), "count", len(f5))
print("failing (reach-cycle label) by n mod 5:", {r:sum(1 for n in fails if n%5==r) for r in range(5)})
