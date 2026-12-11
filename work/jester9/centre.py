import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
import model as _m
L=150
def shield3(hs,d=3,fn=None):
    """3-adic classes (E,dd): all large b = B* mod 288*2^L with b-B* = dd mod 3^E are in Shield (B*=82+288 hs). dd is a multiple of 9."""
    Bs=82+288*hs; xs=288*2**L; x0=Bs%xs
    S=sh(x0,xs,d) if fn is None else shifted(fn,x0,xs)
    out=set()
    for (M,r) in S:
        assert M==3**v(M,3),(hs,M)
        E=v(M,3)+2
        out.add((E,(x0+xs*r-Bs)%3**E))
    return out
def share(cl):  # relative to displacement = 0 mod 9
    return dens(reduce_([(3**(E-2),(dd//9)%3**(E-2)) for E,dd in cl]))
if __name__=='__main__':
    import time; t=time.time()
    for hs in [-4,-6,-8,-10,-12,-20,-22,-24,-28,-32,-34,-36,-38,-44,178,0]:
        c3=shield3(hs); c2=shield3(hs,2)
        f=shield3(hs,fn=foot); rb=shield3(hs,fn=lambda a,b: rebooked(a,b,3)); ce=shield3(hs,fn=fast_cheapedge)
        print(hs,'Foot share %.4g Rebooked %.4g CheapEdge %.4g Shield %.4g (%d classes; depth2 same: %s)'%(float(share(f)),float(share(rb)),float(share(ce)),float(share(c3)),len(c3),c2==c3),sorted(c3)[:6],'%.0fs'%(time.time()-t),'lowfail',len(_m.LOWFAIL),flush=True)
