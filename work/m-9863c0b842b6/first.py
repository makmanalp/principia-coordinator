import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dp import run
import math
sl=int(sys.argv[3])
for n in range(int(sys.argv[1]),int(sys.argv[2])):
    for e in (0,1):
        s0=n+5; J=math.ceil(math.log2(3)*s0)+sl
        res,_=run(n,e,J)
        first=min(res) if res else None
        print('h',3+2*n+e,'s0',s0,'J',J,'first',first,'excess over log2(3)*s0: %s'%(('%.1f'%(first-math.log2(3)*s0)) if first else '>%d'%sl),'classes',(res[first]*2**(first-1)) if first else None,'total mass<=J %.3e'%float(sum(res.values())),flush=True)
