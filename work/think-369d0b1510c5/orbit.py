# Symbolic check of the source orbits. Source n = 2^a * Z / 3^b - 17, Z = 2^(H+3) v + 1.
# Phase 1 (a steps): parity word of -17 (the 11-cycle of 3x+1 on negatives). Phase 2: 2-adic rational r = 3^(o-b) - c ... followed for H+3 steps.
from fractions import Fraction as F
def T(x):
    # shortcut map on rationals with odd denominator
    return x/2 if x.numerator%2==0 else (3*x+1)/2
for name,a,b in [('parent1',108,70),('parent2',163,105),('crossed',240,158)]:
    x=F(-17); o=0; minr=None
    for i in range(1,a+1):
        o+=x.numerator%2; x=T(x)
        r=F(3**o,2**i); assert r>1
    # after a steps: value = x + 3^(o-b) * Z ; with Z = 1 + 2^(H+3) v : 2-adic constant part c = x + 3^(o-b)
    c=x+F(3)**(o-b); scale=F(3)**(o-b)   # value = c + scale*2^(H+3) v ; n ~ (2^a/3^b) 2^(H+3) v
    base=F(2**a,3**b)
    print(name,'after',a,'steps: cycle elt',x,'odd',o,' const',c,' coefficient 3^%d'%(o-b),' coefficient/n-coefficient =',float(scale/base))
    seen={}; k=0; o2=0; minratio=scale/base; traj=[]
    while c not in seen:
        seen[c]=(k,o2); traj.append(c)
        o2+=c.numerator%2; c=T(c); k+=1
        minratio=min(minratio, scale*F(3**o2,2**k)/base)
    k0,o0=seen[c]
    print('   const orbit:',[str(t) for t in traj[:8]],'... enters cycle at step',k0,'cycle len',k-k0,'odd in cycle',o2-o0,'cycle min',min(traj[k0:]),'max |c|',max(abs(t) for t in traj))
    print('   min over transient+first cycle of (coefficient of 2^(H+3)v)/(n coefficient) =',float(minratio))
