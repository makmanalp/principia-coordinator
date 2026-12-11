import random, sys
from fractions import Fraction
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def cyc(x, lim=10**5):
    seen={}
    i=0
    while x not in seen:
        seen[x]=i; x=T(x); i+=1
    c=[x]; y=T(x)
    while y!=x: c.append(y); y=T(y)
    return min(c,key=abs), len(c), seen[x]
def Tq(x):  # rational with odd denominator
    return x/2 if x.numerator%2==0 else (3*x+1)/2
def cycq(x):
    seen={}; i=0
    while x not in seen:
        seen[x]=i; x=Tq(x); i+=1
    c=[x]; y=Tq(x)
    while y!=x: c.append(y); y=Tq(y)
    return sorted(c,key=abs)[0], len(c), seen[x]
print("ANCHORS")
for name,h in (("-1",Fraction(-1)),("-2/3",Fraction(-2,3)),("0",Fraction(0))):
    B=82+288*h
    print(name,"B=",B,"cycle",cycq(B),"| 9B-1=",9*B-1,"cycle",cycq(9*B-1))
def stats(h):
    B=82+288*h; x=B; y=9*B-1
    t=0; ox=oy=0; tx=ty=None; tm=None; vm=None
    while tx is None or ty is None:
        if x==y and tm is None: tm=t; vm=x
        if x==1 and tx is None: tx=(t,ox)
        if y==1 and ty is None: ty=(t,oy)
        ox+=x&1; oy+=y&1
        x=T(x); y=T(y); t+=1
    if tm is None:
        # after both in cycle: same phase?
        if (tx[0]-ty[0])%2==0: tm=max(tx[0],ty[0]); vm=1
    chi=(2*ty[1]-ty[0])-(2*tx[1]-tx[0])+4
    return tx,ty,tm,vm,chi
print("SHADOWS of -1: h=2^L-1")
for L in (30,50,100,200,400,800,1600,3200):
    h=2**L-1
    tx,ty,tm,vm,chi=stats(h)
    print(L,"stop",tx[0],ty[0],"D/L=%.2f"%(max(tx[0],ty[0])/L),"merge clock",tm,"at>2" if (vm and vm>2) else "cycle/none","chi",chi)
print("SHADOWS of -2/3: h=(2^L-2)/3, L odd")
for L in (31,51,101,201,401,801,1601,3201):
    h=(2**L-2)//3
    tx,ty,tm,vm,chi=stats(h)
    print(L,"stop",tx[0],ty[0],"D/L=%.2f"%(max(tx[0],ty[0])/(L-1)),"merge clock",tm,"at>2" if (vm and vm>2) else "cycle/none","chi",chi)
random.seed(20261211)
for fam,gen in (("even",lambda: 2*random.getrandbits(199)|(1<<199)),("7mod8",lambda:(random.getrandbits(197)<<3|7)|(1<<199))):
    n=500; shallow=late=cyc_same=never=0; ratios=[]; chi0=0; minD=10**9; minratio=9
    fusz=0
    for _ in range(n):
        h=gen(); L=h.bit_length()
        tx,ty,tm,vm,chi=stats(h)
        D=max(tx[0],ty[0]); ratios.append(D/L); minD=min(minD,D)
        if tm is None: never+=1
        elif vm>2 and tm<=L+5: shallow+=1
        elif vm>2: late+=1
        else: cyc_same+=1
        if chi==0: chi0+=1
        if tm is not None and vm>2 and chi!=0: fusz+=1
    ratios.sort()
    print(fam,"n",n,"| merged within bit length",shallow,"| merged later above 2",late,"| only in cycle same phase",cyc_same,"| never (opposite phase)",never,
          "| D/L min %.2f med %.2f max %.2f"%(ratios[0],ratios[n//2],ratios[-1]),"| D<=L:",sum(r<=1 for r in ratios),"| chi=0:",chi0,"| merged>2 with chi!=0:",fusz)
