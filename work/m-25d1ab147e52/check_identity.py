# Independent stdlib check (exact fractions) of the clock-sum identity used in clock.c:
#   sum_{h<H} S_n(h) = sum_x (H - 2 p_H(x))/x ; its Cesaro limit in H is  sum_x D(x)/x,
#   D(x) = tau - 2 p_tau + (Cesaro mean of prefix sign sums on the cycle).
from fractions import Fraction as F
import sys
def run(d,n):
    lo=-(-4**n//3**n); hi=-(-3*4**n//3**n)
    T=lambda v: (3*v+d)//2 if v&1 else v//2
    Hbig=2000; per=4
    tot=[F(0)]*per; Hn=F(0)
    for x in range(lo,hi):
        w=F(1,x); Hn+=w; v=x; acc=0; vals=[]
        for h in range(Hbig+per):
            if h>=Hbig: vals.append(acc)      # acc = h - 2 p_h
            acc+= -1 if v&1 else 1; v=T(v)
        for r in range(per): tot[r]+=w*vals[r]
    D=sum(tot)/per/Hn
    return float(D)
for d,n,ref in ((1,20,-0.040136),(7,20,1.754050),(1,15,-0.0512),(7,15,1.8995)):
    print(d,n,'Cesaro clock-sum / H_n = %.6f   clock.c Dinf = %.6f'%(run(d,n),ref))
