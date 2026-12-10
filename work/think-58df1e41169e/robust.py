import sys; sys.path.insert(0,"/private/tmp/claude-501/s/990722999094/scratchpad/pillock")
from fractions import Fraction as Fr
from g import *
from mixed_fn import cell
u2=Fr(-13,9); u3=-103
for (n,m,cap,ms) in [(40,16,10**6,64),(40,16,10**6,1024),(60,24,10**6,1024),(60,14,10**6,1024)]:
    a,s=cell(u2,u3,n,m)
    R=reach(a,s,cap,True,ms)
    Ab,Sb=2*a,2*s
    fins=[x for x in R if fin(x,Ab,Sb)]
    gates=[(R[x],Fr(x[1],s)) for x in R if any(c in R[x] for c in "GR")]
    odd=[x for x in R if x[0]%2==1 and x[1]%2==0]
    # fork closure test: can any odd form be forked with both children finishing by plain words (exhaustive within bound)?
    print(f"n={n} m={m} maxslope={ms}: reachable forms {len(R)} (exhausted={len(R)<cap}), finishing {len(fins)}, forms reached through a gate {len(gates)}, min slope {min(Fr(x[1],s) for x in R)}, parent free on cell: {permit((2*a,2*s))}",flush=True)
    print("    gate words (first 6):",sorted(gates,key=lambda t:t[1])[:6])
