import sys
from fractions import Fraction as F
sys.path.insert(0,'.')
from ub import search,helpers
thrs=[F(x) for x in sys.argv[4].split(',')]
q=int(sys.argv[3])
for s in range(int(sys.argv[1]),int(sys.argv[2])+1):
    M2=2**s; r2=(-26*pow(81,-1,M2))%M2
    for r3 in range(3**q):
        M=M2*3**q
        r=next(x for x in range(r2,M,M2) if x%3**q==r3)
        A0=(91+288*r,288*M)
        res=None
        for thr in thrs:
            ok,info=search(A0,None,thr,10**9,max(64,int(thr)*4),maxnodes=60000)
            if ok:
                res=(thr,helpers(info,A0),''.join(l[0][0][0] for l in info)); break
        print(s,q,r3,'OPEN (nodes %s)'%info if res is None else ('thr<=%s'%res[0], [(h[0],h[1][1],h[2]) for h in res[1]], res[2]))
        sys.stdout.flush()
