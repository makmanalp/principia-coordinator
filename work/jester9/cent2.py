import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
import model as _m, pickle, time
from centre import shield3,share
def T(n): return n//2 if n%2==0 else (3*n+1)//2
CYC={1:'1',2:'1',-1:'-1',-5:'-5',-7:'-5',-10:'-5',0:'0'}
x=-17
for _ in range(11): CYC[x]='-17'; x=T(x)
def clock(n):
    j=0
    while n not in CYC: n=T(n); j+=1
    return j,CYC[n]
if __name__=='__main__':
    cands,ok=pickle.load(open('cand.pkl','rb'))
    t=time.time(); res={}
    N=int(sys.argv[1])
    for Bs in ok[:N]:
        hs=(Bs-82)//288
        c3=shield3(hs)
        lo=clock(Bs); up=clock(9*Bs-1)
        res[hs]=(c3,lo,up)
        zero=[(E,d) for E,d in c3 if d==0]
        print('h*=%d B*=%d arms: lower %s upper %s | Shield classes %d share %.4g fixed-point class %s | Rebooked share %.4g'%(hs,Bs,lo,up,len(c3),float(share(c3)),zero,float(share(shield3(hs,fn=lambda a,b: rebooked(a,b,3))))),sorted(c3)[:4],flush=True)
    pickle.dump(res,open('cent2.pkl','wb'))
    print('lowfail',len(_m.LOWFAIL),'%.0fs'%(time.time()-t))
