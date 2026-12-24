from math import log, log2, ceil
L3=lambda x: log(x)/log(3)
def h2(p): return -p*log2(p)-(1-p)*log2(1-p)
# Rhin as quoted: Lambda >= ln2/(360 K^13.3); check S^-13.3 >= that for S <= 1.6K
print("S/K bound for S^-13.3 >= ln2/(360 K^13.3): S <= %.4f K"%((360/log(2))**(1/13.3)))
x=log2(10**10)
for L in (2,3,int(x)):
    lp1 = L*L3(2) + 14.3*x/log2(3) + L3(360/(3*log(2))) + 2
    print("K=10^10 L=%d: l+1 <= %.3f ; 9.855 log2K = %.3f"%(L,lp1,9.855*x))
def rho_min(target,Lv):
    lo,hi=1e-9,0.5
    for _ in range(100):
        m=(lo+hi)/2
        if h2(m)+m*log2(Lv-1)<target: lo=m
        else: hi=m
    return hi
for e in (10,20,100,1000):
    x=e*log2(10); l=ceil(3*L3(2)+14.3*x/log2(3)+L3(360/(3*log(2))))
    t0=(x-log2(l+1))/l; th=(0.5*x-log2(l+1))/l
    print("K=10^%d L=3 l=%d: rho > %.4f (vs constants), > %.4f (vs <sqrtK changes)"%(e,l,rho_min(t0,3),rho_min(th,3)))
