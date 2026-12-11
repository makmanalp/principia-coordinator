import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
import model as _m
import time,collections,pickle,functools
print=functools.partial(print,flush=True)
red=[g for g in PURE if not any(h!=g and g[1]%h[1]==0 and g[0]%h[1]==h[0] for h in PURE)]
t=time.time(); out={}
tot=Fr(0); totr=Fr(0); nfull=0; nempty=0; mism=0
for n,(c,s) in enumerate(red):
    S3=sh(c,s,3); S2=sh(c,s,2); S1=sh(c,s,1); R=reb(c,s,3)
    if S3!=S2: mism+=1
    d=dens(S3); out[(c,s)]=(S3,S1==S3,dens(R))
    tot+=d*Fr(576,s); totr+=dens(R)*Fr(576,s)
    if full(S3): nfull+=1
    if not S3: nempty+=1
    if n%50==0: print(n,c,s,len(S3),float(d),float(dens(R)),'%.0fs'%(time.time()-t),'lowfail',len(_m.LOWFAIL))
print('gates',len(red),'full',nfull,'empty',nempty,'depth2!=depth3',mism,'depth1==depth3',sum(1 for v_ in out.values() if v_[1]))
gd=sum(Fr(576,s) for c,s in red)
print('gate share of H1 %.6g ; Shield inside pure gates share of H1 %.6g ; relative %.6g ; Rebooked share %.6g rel %.6g'%(float(gd),float(tot),float(tot/gd),float(totr),float(totr/gd)))
print('lowfail',len(_m.LOWFAIL))
pickle.dump(out,open('pure.pkl','wb'))
# h = 100 mod 288
for d in (1,2,3,4):
    S=sh(28882,82944,d); print('h=100 mod 288 depth',d,'classes',len(S),'density',float(dens(S)),'rebooked',float(dens(reb(28882,82944,d))),'%.0fs'%(time.time()-t))
pickle.dump(S,open('h100.pkl','wb'))
print('lowfail',len(_m.LOWFAIL))
ds=sorted([(dens(v_[0]),k) for k,v_ in out.items()],reverse=True)[:8]
for d,k in ds: print(k,float(d),len(out[k][0]),collections.Counter((v(M,2),v(M,3)) for M,r in out[k][0]).most_common(5))
