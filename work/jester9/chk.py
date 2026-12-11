import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import common, model as _m, time, functools
from common import *
print=functools.partial(print,flush=True)
t=time.time()
orig=common.cheapedge   # Dunce7's original (imported before the patch)
assert orig is not fast_cheapedge
for hs in (388,-1916):
    Bs=82+288*hs; xs=288*2**150; x0=Bs%xs
    A=shifted(fast_cheapedge,x0,xs); B=shifted(orig,x0,xs)
    print('centre',hs,'indexed cheapedge == original model cheapedge:',A==B,len(A),'%.0fs'%(time.time()-t))
xs=2**24*9; x0=1742482
for thr in (76,90,110):
    n0=len(_m.LOWFAIL)
    try:
        S=shifted(shield,x0,xs,3,by=(2**thr)//xs+1); print('6050 class full for b>=2^%d:'%thr,full(S),'lowfail new',len(_m.LOWFAIL)-n0,'%.0fs'%(time.time()-t))
    except AssertionError: print('thr',thr,'assert t0>=B1 failed')
