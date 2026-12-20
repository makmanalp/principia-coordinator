from fractions import Fraction as F
from itertools import product
import sys
def step(g,q,b,x): return ((3 if q else 1)*x + (F(-2) if b else g))/2
def ev(g,w):
    x=F(0)
    for q,b in w: x=step(g,q,b,x)
    return x
def fp(g,b0,g0,g1,b1): return ev(g,[(False,True)]*b0+[(False,False)]*g0+[(True,False)]*g1+[(True,True)]*b1)
L=int(sys.argv[1]); bad=0; n=0
letters=[(a,b) for a in (False,True) for b in (False,True)]
gs=[F(1,1000),F(1,7),F(1,3),F(1,2),F(2,3),F(1),F(2),F(5)]
for g in gs:
  best={}
  for l in range(L+1):
    for w in product(letters,repeat=l):
      r=sum(1 for x in w if x[1]); k=sum(1 for x in w if x[0]); h=l-r
      key=(r,k,h); v=ev(g,w)
      if key not in best or v>best[key]: best[key]=v
  for (r,k,h),v in best.items():
    if k>h: continue
    if not g*(2**(h-k)-1) >= 2*(1-F(1,2**r)): continue
    n+=1
    if not any(v<=fp(g,r-b1,h-(k-b1),k-b1,b1) for b1 in range(min(r,k)+1)):
      bad+=1; print("FAIL",g,r,k,h,v)
print("cases",n,"bad",bad)
