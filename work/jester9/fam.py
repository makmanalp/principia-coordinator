import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
import model as _m, pickle, time, functools
from centre import shield3,share
from cent2 import clock,T
print=functools.partial(print,flush=True)
def cls(c3): return reduce_([(3**(E-2),(d//9)%3**(E-2)) for E,d in c3])   # classes of D/9
def pre(c3,j,i):
    """classes of D/9 such that helper displacement D*3^i/2^j lies in c3"""
    out=[]
    for E,d in c3:
        m=3**E
        if i==0: out.append((3**(E-2),((d*pow(2,j,m))%m)//9))
        else:
            # D*3^i = 2^j d mod 3^E ; D=9x : 9*3^i x = 2^j d mod 3^E
            rhs=(d*pow(2,j,m))%m
            if E<=2+i:
                if d==0: out.append((1,0))
                continue
            if rhs%(9*3**i): continue
            out.append((3**(E-2-i),(rhs//(9*3**i))%3**(E-2-i)))
    return reduce_(out)
def both(c3,j,i): return inter(cls(c3),pre(c3,j,i))
HELP=[(1,0),(2,1),(6,0),(12,0)]
if __name__=='__main__':
    t=time.time()
    # (A) small-k check at Gormless centres: is any shell point in Shield for 20<=k<160 ?
    for hs in [-4,-6,-8,-10,-12,-20,-22,-24,-28,-32,-34,-36,-38,-44]:
        Bs=82+288*hs; hit=[]
        for k in range(50,160):
            xs=288*2**(k+1); S=sh((Bs+288*2**k)%xs,xs,3)
            if S: hit.append((k,float(dens(S))))
        print('centre',hs,'shells k in [50,160) with any Shield point:',hit,'%.0fs'%(time.time()-t))
    # (B) pair table at the 60 smallest candidate centres
    res=pickle.load(open('cent2.pkl','rb'))
    for hs,(c3,lo,up) in res.items():
        if not c3: continue
        row=[(j,i,float(dens(both(c3,j,i)))) for (j,i) in HELP]
        best=max(((float(dens(both(c3,j,i))),j,i) for j in range(1,13) for i in range(0,8) if 3**i<2**j))
        print('h*=%d clocks %d/%d cycles %s/%s Shield share %.4g ; both-in-Shield share'%(hs,lo[0],up[0],lo[1],up[1],float(share(c3))),' '.join('(%d,%d): %.4g'%r for r in row),'; best j<=12: (%d,%d) %.4g'%(best[1],best[2],best[0]))
    print('lowfail',len(_m.LOWFAIL))
