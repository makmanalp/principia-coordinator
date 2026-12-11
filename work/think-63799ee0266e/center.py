# Rational-center check for the variable-clock family.  Bonehead6, exact integers/rationals.
# Center C' = B_lim = 66440779/(8*517727) (lower arm), 9*B_lim-1 (upper arm).  D=517727, a=3.
from fractions import Fraction as Fr
import sys
D=517727; K=196609; A=3
Bl=Fr(66440779,8*D)
def res3(x): return x.numerator*pow(x.denominator,-1,3)%3
def targets(c):
    lev=[c]
    for _ in range(A):
        nx=[]
        for x in lev:
            nx.append(2*x)
            if res3(x)==2: nx.append((2*x-1)/3)
        lev=nx
    out=set()
    for x in lev:
        assert x>0 and (x*D).denominator==1, x
        out.add(int(x*D))
    return out
for name,c in (('lower',Bl),('upper',9*Bl-1)):
    tg=targets(c)
    pmax=(c*D/K) if name=='lower' else (Bl*D/K)
    print(name,'center',c,float(c),'targets*D',sorted(tg),'as x:',[round(t/D,3) for t in sorted(tg)],'pmax',float(pmax))
    status={}   # p -> True if forward orbit (including p) hits a target
    cyc=set(); mx=0; hits=[]
    for p0 in range(1,D//2+1):
        path=[]; p=p0; seen=set()
        while p not in status and p not in seen:
            seen.add(p); path.append(p); mx=max(mx,p)
            p = p//2 if p%2==0 else (3*p+D)//2
        if p in status: h=status[p]
        else:
            # new cycle found starting at p
            i=path.index(p); c_=path[i:]; cyc.add(min(c_)); h=any(z in tg for z in c_)
            for z in c_: status[z]=h
            path=path[:i]
        for z in reversed(path):
            h = h or (z in tg); status[z]=h
        if status[p0]: hits.append(p0)
    print('  starts 1..D//2:',D//2,'max orbit value',mx,'cycles (min numerators)',sorted(cyc),'starts hitting a target:',len(hits),hits[:10])
    print('  targets in status (visited by some orbit):',[t for t in tg if t in status])
