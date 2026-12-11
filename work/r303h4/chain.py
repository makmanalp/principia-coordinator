import sys
from fractions import Fraction as F
sys.path.insert(0,'.')
from ub import search,helpers
r,M,thr,cap,mx=int(sys.argv[1]),int(sys.argv[2]),F(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
A0=(91+288*r,288*M)
ok,info=search(A0,None,thr,10**9,cap,maxnodes=mx)
print(ok, info if not ok else '')
if ok:
    for h in helpers(info,A0): print(h)
    print(' '.join(l[0][0] for l in info))
