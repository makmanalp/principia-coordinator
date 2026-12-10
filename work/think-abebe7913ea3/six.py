import sys; sys.path.insert(0,'.')
from cov import *
from tree import lowcert
from fractions import Fraction as F
import collections
def run(roots,D0,dmax,J):
    stats=collections.defaultdict(lambda:[0,0,0]); certs=[]; opens=[]
    def rec(a,D,d):
        if dead(a,D) is not None: stats[d][0]+=1; return
        r=lowcert(a,D,J)
        if r: stats[d][1]+=1; certs.append((a,D,r)); return
        if d==dmax: stats[d][2]+=1; opens.append((a,D)); return
        rec(a,2*D,d+1); rec(a+D,2*D,d+1)
    for a in roots: rec(a,D0,0)
    return stats,certs,opens
for e in (1,2,3):
    D0=4*3**e
    roots=[a for a in range(D0) if a%12 in (2,4,7,8,10,11)]
    dmax=int(sys.argv[1])
    stats,certs,opens=run(roots,D0,dmax,32)
    cc=F(0);dd=F(0);n=len(roots)
    print("ternary depth e=%d, roots %d"%(e,n))
    for d in sorted(stats):
        cc+=F(stats[d][1],n*2**d); dd+=F(stats[d][0],n*2**d)
        print("  v2(D)=%d dead %d cert %d | cum cert %.4f cum dead %.4f open %.4f"%(d+2,stats[d][0],stats[d][1],cc,dd,1-cc-dd))
    if e==1:
        for a,D,r in sorted(certs,key=lambda z:z[1])[:14]: print("   cert t=%d mod %d: (k,j,x,L)=%s"%(a,D,r))
    # min t among opens that is live integer? list smallest open branch reps
