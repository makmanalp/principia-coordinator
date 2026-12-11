import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import pickle,functools,time
from cent2 import clock,T
print=functools.partial(print,flush=True)
cands,ok=pickle.load(open('cand.pkl','rb'))
pos=[]
for Bs in ok:
    if Bs<0: continue
    lo=clock(Bs); up=clock(9*Bs-1); j=max(lo[0],up[0])
    pos.append((j,Bs))
pos.sort()
import collections
print('positive candidate centres',len(pos),'clock min/median',pos[0],pos[len(pos)//2][0],'count clock<=60:',sum(1 for j,b in pos if j<=60),'<=80:',sum(1 for j,b in pos if j<=80))
print('upper bound if all were full: sum 2^-(j-4) =',sum(2.0**-(j-4) for j,b in pos))
from common import *
from centre import shield3,share
from fam import both,cls
t=time.time(); tot=Fr(0); rows=[]
for j,Bs in pos:
    if j>80: break
    hs=(Bs-82)//288; c3=shield3(hs)
    b21=dens(both(c3,2,1)) if c3 else Fr(0)
    contrib=b21*Fr(1,2**(j-4)); tot+=contrib
    rows.append((float(contrib),hs,j,float(share(c3)) if c3 else 0.0,float(b21)))
rows.sort(reverse=True)
print('seeds with clock<=80:',len(rows),'with nonzero (2,1) both-share:',sum(1 for r in rows if r[0]>0),'total share of H1 parents: %.4g'%float(tot),'%.0fs'%(time.time()-t))
for r in rows[:12]: print('  contrib %.3g h*=%d clock %d Shield share %.4g both(2,1) %.4g'%r)
