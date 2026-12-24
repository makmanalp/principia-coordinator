# Duet Fugue: recompute Theorem B onset at alpha=3/10, C=1 (floats; histograms from n-f2d1a2e084 §4 as data).
from math import log, floor, ceil
L3=lambda x: log(x)/log(3)
H5=[13387,9655,7863,4723,2024,930,262,79,29,1]
H7=[772858,610421,507607,348379,185904,114872,54881,30462,13372,6554,2601,1344,392,129,75,11,5,1]
assert sum(H5)==38953 and sum((i+1)*n for i,n in enumerate(H5))==93615
assert sum(H7)==2649868 and sum((i+1)*n for i,n in enumerate(H7))==7395585
Z=lambda H,t: sum(n*(s+1)**(1+t) for s,n in enumerate(H))
a=log(3)/log(2); phi=(8-5*a)/(2*a-3)
def kappa(al):
    t=1/al
    return al*((7*a-11)*L3(Z(H5,t))+(8-5*a)*L3(Z(H7,t)))
print("phi=%.6f kappa(3/10)=%.9f kappa(3/8)=%.6f"%(phi,kappa(0.3),kappa(3/8)))
def c(mu): return (1+mu)*L3(1+mu)-mu*L3(mu)
def NW(W): return 5*W+2*floor(W*(phi-1e-25))
def run(al, C=1.0, Wmax=3000):
    nu=L3(4/3*(log(2)+1e-30)/C)
    coef=(2/3)*(log(2)+1e-30)/(C*(2*a-3)*(1-1e-9))
    res={}
    for W in range(2,Wmax+1):
        x=(NW(W-1)-nu)/(1+al)
        best=-1e9
        for R in range(max(1,round(al/(1+al)*W)-3), round(al/(1+al)*W)+4):
            if R<1 or R>W: continue
            t=(W-R)/R; k=5*R+2*floor(R*(phi-1e-25))
            lam=L3(Z(H5,t))+phi*(L3(Z(H7,t))-L3(Z(H5,t)))
            mu3=3*coef*3**(al*x-k); mu7=21*coef*3**(al*x-k)
            rhs=L3(W+1)+c(mu3)+c(mu7)+R*lam/(1-1e-9)+2.7e-9*(W-R)
            lhs=x-L3(1/(2*a-3))-1e-8
            best=max(best,lhs-rhs)
        res[W]=(x,best)
    return res
r=run(0.3)
W0=min(W for W in r if all(r[V][1]>0 for V in r if V>=W))
print("alpha=0.3: first W from which all checked windows succeed:",W0, "x=%.4f log10K0=%.3f diff=%.3f; W0-1 diff=%.3f"%(r[W0][0], r[W0][0]*log(3)/log(10), r[W0][1], r[W0-1][1]))
print("min diff over W0..3000: %.3f; diff at 3000: %.2f"%(min(r[V][1] for V in r if V>=W0), r[3000][1]))
lst=sorted(((r[V][1],V) for V in r if V>=24))[:5]
print("smallest diffs (diff,W):",[(round(d,3),W) for d,W in lst])
r2=run(0.3,Wmax=20000)
print("min diff W in [24,20000]: %.3f"%min(r2[V][1] for V in r2 if V>=24))
