import sys
from fractions import Fraction as F
sys.path.insert(0,'.')
from ub import search,helpers
thrs=[F(x) for x in sys.argv[3].split(',')]
for s in range(int(sys.argv[1]),int(sys.argv[2])+1):
    M=2**s; r=(-26*pow(81,-1,M))%M
    A0=(91+288*r,288*M)
    res=None
    for thr in thrs:
        ok,info=search(A0,None,thr,10**9,max(64,int(thr)*4),maxnodes=150000)
        if ok:
            res=(thr,helpers(info,A0),''.join(l[0][0][0] for l in info)); break
    print(s,r,'OPEN (nodes %s)'%info if res is None else ('thr<=%s'%res[0], [(h[0],h[1][1],h[2]) for h in res[1]], len(res[2])))
    sys.stdout.flush()
