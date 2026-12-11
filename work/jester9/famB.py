import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import pickle
from fam import *
res=pickle.load(open('cent2.pkl','rb'))
n=0
for hs,(c3,lo,up) in res.items():
    if not c3: continue
    row=[(j,i,float(dens(both(c3,j,i)))) for (j,i) in HELP]
    best=max(((float(dens(both(c3,j,i))),j,i) for j in range(1,13) for i in range(0,8) if 3**i<2**j))
    if best[0]>0: n+=1
    print('h*=%d clocks %d/%d cycles %s/%s Shield share %.4g ; both-in-Shield'%(hs,lo[0],up[0],lo[1],up[1],float(share(c3))),' '.join('(%d,%d): %.4g'%r for r in row),'; best j<=12: (%d,%d) %.4g'%(best[1],best[2],best[0]))
print('centres with Shield nonempty',sum(1 for v_ in res.values() if v_[0]),'with some Shield-to-Shield helper j<=12:',n, 'lowfail')
# small-k check for remaining centres
for hs in [-28,-32,-34,-36,-38,-44]:
    Bs=82+288*hs; hit=[]
    for k in range(50,160):
        xs=288*2**(k+1); S=sh((Bs+288*2**k)%xs,xs,3)
        if S: hit.append((k,float(dens(S))))
    print('centre',hs,'shells k in [50,160) with any Shield point:',hit)
