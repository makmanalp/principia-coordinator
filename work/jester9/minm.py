import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
import model as _m, time, functools
print=functools.partial(print,flush=True)
t=time.time()
def isfull(Bs,m,e,thr=None):
    xs=2**m*3**e; x0=Bs%xs
    by=BIG if thr is None else (2**thr)//xs+1
    S=shifted(shield,x0,xs,3,by=by)
    return full(S)
for hs,e in ((6050,2),(388,8),(-1916,8),(690,6),(1826,4)):
    Bs=82+288*hs
    lo,hi=6,80     # find least m with full (monotone)
    assert isfull(Bs,hi,e)
    while hi-lo>1:
        mid=(lo+hi)//2
        if isfull(Bs,mid,e): hi=mid
        else: lo=mid
    xs=2**hi*3**e
    n0=len(_m.LOWFAIL)
    thr_ok=None
    for thr in (130,150,200,260):
        try:
            if isfull(Bs,hi,e,thr) and len(_m.LOWFAIL)==n0: thr_ok=thr;break
        except AssertionError: pass
        n0=len(_m.LOWFAIL)
    print('h*=%d B*=%d: Shield contains all b = %d mod 2^%d*3^%d (=%d) with b >= 2^%s ; not for 2^%d ; %.0fs'%(hs,Bs,Bs%xs,hi,e,xs,thr_ok,hi-1,time.time()-t))
