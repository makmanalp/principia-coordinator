import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
for hs in [-28,-32,-34,-36]:
    Bs=82+288*hs; hit=[]
    for k in range(50,160):
        xs=288*2**(k+1); S=sh((Bs+288*2**k)%xs,xs,3)
        if S: hit.append((k,float(dens(S))))
    print('centre',hs,'shells k in [50,160) with any Shield point:',hit,flush=True)
