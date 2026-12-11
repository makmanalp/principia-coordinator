import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import time; t=time.time()
from common import *
print('load %.0fs'%(time.time()-t),'CS sizes',sum(map(len,CS)),max(map(len,CS)),'empty',sum(1 for c in CS if not c),'CS dens mean',float(sum(dens(frozenset(c)) for c in CS[:60])/60),flush=True)
for c,s in ((51346,147456),(107794,1179648)):
    for nm,f in (('edge_target',edge_target),('cheapedge',fast_cheapedge)):
        S=shifted(f,c,s); print(nm,len(S),float(dens(S)),'%.1fs'%(time.time()-t),flush=True)
    for d in (1,2,3):
        S=sh(c,s,d); print(d,len(S),float(dens(S)),'%.1fs'%(time.time()-t),len(_m.LOWFAIL),flush=True)
