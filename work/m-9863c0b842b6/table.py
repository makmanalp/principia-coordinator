import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dp import run
from fractions import Fraction
import math
J=int(sys.argv[1]); marks=[int(x) for x in sys.argv[4].split(',')]
for n in range(int(sys.argv[2]),int(sys.argv[3])):
    for e in (0,1):
        res,_=run(n,e,J)
        first=min(res) if res else None
        lb=None
        cum=[float(sum(v for j,v in res.items() if j<=m)) for m in marks if m<=J]
        print('h',3+2*n+e,'n',n,'e',e,'s0',n+5,'first',first,'nclasses@first',(res[first]*2**(first-1)) if first else None,'1.585*s0=%.1f'%(math.log2(3)*(n+5)),'cum@'+sys.argv[4],' '.join('%.3e'%c for c in cum),flush=True)
