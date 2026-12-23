import sys
from math import log2
sys.path.insert(0, "/tmp/claude-0/s/483879658275/scratchpad/j7")
from redrep import generate, primitive, ell
nmax=int(sys.argv[1]); g=log2(3)
red=generate(nmax)
tot=inr=viol=ex27=eq=0; ex27_list=[]; margin1=0
for w in red:
    S=len(w)
    if S<3 or not primitive(w): continue
    tot+=1; e=ell(w); K=w.count("1")
    if 3*e < S-1: viol+=1
    if 3*e == S-1: eq+=1
    if K*g < S < 2*K:
        inr+=1
        if 27*e < 10*S:
            ex27+=1; ex27_list.append((S,e,w))
print("S<=%d: primitive Red necklaces %d, in cycle range %d, violations of 3ell>=S-1: %d, equality cases: %d"%(nmax,tot,inr,viol,eq))
print("in-range with ell < 10S/27: %d"%ex27)
from collections import Counter
print("by S:", sorted(Counter(s for s,_,_ in ex27_list).items()))
for t in sorted(ex27_list)[-6:]: print(" ", t[0], t[1], t[2])
