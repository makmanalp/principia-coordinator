import sys, json
from math import log, floor
exec(open('onset75_check.py').read().split("W0=1014")[0].replace("N=json.load(open(sys.argv[1]))","N=json.load(open('N75.json'))"))
def cap(n2,n25,n3): return 2*n2+floor(2.5*n25)+3*n3
def mincost(R,need):
    best=None
    def consider(n2,n3):
        nonlocal best
        n25=R-1-n2-n3
        if n25<0 or cap(n2,n25,n3)<need: return
        cst=n2*lam[2.0]+n25*lam[2.5]+n3*lam[3.0]
        if best is None or cst<best[0]: best=(cst,n2,n25,n3)
    base=floor(2.5*(R-1))
    if base>=need:
        e=int((base-need)/0.5)+3
        for n2 in range(max(0,e-6),min(R-1,e)+1): consider(n2,0)
        consider(0,0)
    else:
        e=int(2*(need-base))+2
        for n3 in range(max(0,e-6),min(R-1,e+4)+1): consider(0,n3)
    for n2 in range(0,3):
        for n3 in range(0,3): consider(n2,n3)
    return best
def bestfull(W,x):
    bd=-1e18; arg=None; r0=round((2*W+5)/7)
    for R in range(max(2,r0-8),min(W,r0+9)):
        m=mincost(R,W-R)
        if m is None: continue
        cst,n2,n25,n3=m
        k=NW(R); mu=3**(alpha*x-k)*coef
        d=x-L3(1/(2*a-3))+L3(1-1e-9)-L3(W+2)-c(3*mu)-c(21*mu)-(endv+cst)/(1-1e-9)-1e-9/(1-1e-9)*((2*n2+2.5*n25+3*n3)*GAM+3*L3(18))
        if d>bd: bd=d; arg=(R,n2,n25,n3)
    return bd,arg
x0=(NW(1013)-nu)/1.4; print("W=1014 left end:",bestfull(1014,x0), " W=1013 left end:", bestfull(1013,(NW(1012)-nu)/1.4))
worst=(1e9,None); fails=[]
for W in range(1014,int(sys.argv[1])+1):
    x=(NW(W-1)-nu)/1.4; d,arg=bestfull(W,x)
    if d<=0: fails.append(W)
    if d<worst[0]: worst=(d,W,arg)
print("failing W:",fails[:20], "count",len(fails)); print("min diff:",worst)
