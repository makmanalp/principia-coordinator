import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
import time,collections
print(len(PURE),collections.Counter(v(s,2) for c,s in PURE))
# containment-reduced
red=[g for g in PURE if not any(h!=g and g[1]%h[1]==0 and g[0]%h[1]==h[0] for h in PURE)]
print('maximal',len(red), 'density in h-even own-one (b=82 mod 576):',float(sum(Fr(576,s) for c,s in red)))
t=time.time()
for c,s in red[:3]:
    for d in (1,2):
        S=shield(c,s,d); print(c,s,d,len(S),float(dens(S)),sorted(S)[:5],'%.1fs'%(time.time()-t),len(LOWFAIL))
