# (a) infinite-state transducer for tau: state (e,r); check against direct computation; count states by BFS to depth 22
# (b) controls restricted to the stay-up type: negative integers and 3x+1091
from fractions import Fraction as F
import random,sys
def par(x): return x.numerator & 1
def T(x): return (3*x+1)/2 if par(x) else x/2
def step(st,b):
    e,r=st
    if b==0:
        o=par(r); return o,(e+o,T(r))
    o=1-par(r); rp=r-F(3)**(e-1); return o,(e-1+o,T(rp))
def tau_tr(bits):
    st=(2,F(-1)); out=[1,1]
    for b in bits:
        o,st=step(st,b); out.append(o)
    return out
random.seed(7); ok=True
for _ in range(3000):
    x=F(random.randint(-10**15,10**15),3**random.randint(0,6)); k=random.randint(1,60)
    bits=[]; y=x
    for _ in range(k): bits.append(par(y)); y=T(y)
    z=4*x-1; ref=[]
    for _ in range(k+2): ref.append(par(z)); z=T(z)
    if ref!=tau_tr(bits): ok=False
print("transducer (e,r) agrees with direct tau on 3000 random rationals:",ok)
lev={(2,F(-1))}
prev=None
for k in range(1,23):
    nxt=set()
    for st in lev:
        for b in (0,1): nxt.add(step(st,b)[1])
    lev=nxt
    print(" depth %2d states %7d ratio %s  e-range [%d,%d]"%(k,len(lev),("%.3f"%(len(lev)/prev) if prev else "-"),min(e for e,_ in lev),max(e for e,_ in lev)))
    prev=len(lev)
