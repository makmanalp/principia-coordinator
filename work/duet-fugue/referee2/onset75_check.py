# Duet Fugue: Theorem B' (n-bc4f34192c) onset scan, C=1, alpha=2/5, from omega computed from N_AB (floats).
import sys, json
from math import log, floor
L3=lambda x: log(x)/log(3)
N=json.load(open(sys.argv[1]))    # {"2":{"55":N,...},"2.5":{...},"3":{...}}
a=log(3)/log(2); phi=(8-5*a)/(2*a-3)
lam={}; 
for ts,d in N.items():
    t=float(ts); p=int(round(2*t))
    om={k:max(0.0,0.5*(L3(int(v))-(3*p+9)*L3(10))) for k,v in d.items()}
    lam[t]=(1-2*phi)*om["55"]+phi*(om["57"]+om["75"])
    print("t=%s omega55=%.6f omega57=%.6f omega75=%.6f lambda=%.6f"%(ts,om["55"],om["57"],om["75"],lam[t]))
print("kappa(2/5) = %.9f"%(0.4*lam[2.5]/(5+2*phi)))
endv=(1-phi)*L3(93615)+phi*L3(7395585); print("end vectors %.6f"%endv)
GAM=13.0   # crude: gamma <= log3(18*maxL/minL) < 13
alpha=0.4; nu=L3(4/3*(log(2)+1e-30)); coef=(2/3)*(log(2)+1e-30)/((2*a-3)*(1-1e-9))
from math import log1p
def c(mu): return (log1p(mu)+mu*log1p(1/mu))/log(3)
NW=lambda W:5*W+2*floor(W*(phi-1e-25))
def best(W,x):
    bd=-1e18; arg=None
    r0=round((2*W+5)/7)
    for R in range(max(2,r0-6),r0+7):
        if R>=W: continue
        k=NW(R); mu=3**(alpha*x-k)*coef
        base=x-L3(1/(2*a-3))+L3(1-1e-9)-L3(W+2)-c(3*mu)-c(21*mu)
        for n3 in range(0,8):
            for n2 in range(0,8):
                n25=R-1-n2-n3
                if n25<0: continue
                if 2*n2+floor(2.5*n25)+3*n3 < W-R: continue
                pay=(endv+n2*lam[2.0]+n25*lam[2.5]+n3*lam[3.0])/(1-1e-9)+1e-9/(1-1e-9)*((2*n2+2.5*n25+3*n3)*GAM+3*L3(18))
                if base-pay>bd: bd=base-pay; arg=(R,n2,n25,n3)
    return bd,arg
W0=1014; x0=(NW(W0-1)-nu)/1.4
d0,arg0=best(W0,x0); print("W0=%d x0=%.3f log10K0=%.3f diff=%.3f choice(R,n2,n25,n3)=%s"%(W0,x0,x0*log(3)/log(10),d0,arg0))
dm,_=best(W0-1,(NW(W0-2)-nu)/1.4); print("window W0-1 at its left end: diff=%.3f"%dm)
worst=(1e9,None)
for W in range(W0, int(sys.argv[2])+1):
    x=(NW(W-1)-nu)/1.4; d,_=best(W,x)
    if d<worst[0]: worst=(d,W)
print("min diff over W in [%d,%s] at left ends: %.3f at W=%d"%(W0,sys.argv[2],worst[0],worst[1]))
