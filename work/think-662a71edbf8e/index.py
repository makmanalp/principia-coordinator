# check: number of components of G_d == index of <2,3> in (Z/d)^*, all d<LIMD prime to 6
import sys,importlib.util
from math import gcd
src=open('sweep.py').read().split("bad=[]")[0]
sys.argv=['x','0']; exec(src)
def index(d):
    H={1};fr=[1]
    while fr:
        x=fr.pop()
        for g in (2,3):
            y=x*g%d
            if y not in H: H.add(y);fr.append(y)
    phi=sum(1 for n in range(1,d) if gcd(n,d)==1)
    return phi//len(H)
mis=[];hist={}
for d in range(5,1200,2):
    if d%3==0: continue
    ns,nc,mult=conn(d); ix=index(d)
    hist[ix]=hist.get(ix,0)+1
    if nc!=ix: mis.append((d,nc,ix))
print('mismatches',mis,'index histogram',sorted(hist.items()))
