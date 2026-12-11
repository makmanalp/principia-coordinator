import re,math
from fractions import Fraction as F
exec(open('<scratch>/lo/graph.py').read().split("print('h6 leaves'")[0])
fac={'224':57,'303':1,'314':57*3}
def worst(r,mod,g,base,step):
    a,b=g[0],g[1]
    # B = base+step*(r+mod*k'), c=a+b k'
    B0=base+step*r; Bs=step*mod
    return max(F(a,B0),F(b,Bs))
cnt=0;share=F(0);rows=[]
for r,mod,gates in h5:
    ws=[]
    for g in gates:
        c=cls(g[0],g[1]); f=c[:3]
        ws.append((float(worst(r,mod,g,523,576))*fac[f],c))
    m=max([w for w,_ in ws],default=0)
    rows.append((m,r,mod))
    if m<1: cnt+=1; share+=F(1,mod)
print('h5 leaves descending at base (all gates W(c)<W(B), est. kappa 81000 x row factor):',cnt,share)
ms=sorted(m for m,_,_ in rows if m>0)
print('min/median/max weighted ratio over gated leaves: %.3g %.3g %.3g'%(ms[0],ms[len(ms)//2],ms[-1]))
print('log2 of max ratio',math.log2(ms[-1]))
# gates by class: min weighted ratio
