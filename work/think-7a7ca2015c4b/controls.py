# controls for the pair (B,4B-1), B = 10 mod 144, stay-up type on n=4B-1
from math import log
from collections import Counter
TH=log(2)/log(3)
def mk(d):
    def T(a): return (3*a+d)//2 if a&1 else a//2
    return T
def cyc(a,T,cache):
    path=[]; seen=set()
    while a not in seen and a not in cache:
        seen.add(a); path.append(a); a=T(a)
    if a in cache: c=cache[a]
    else:
        i=path.index(a); loop=path[i:]; c=(min(loop,key=abs),len(loop),sum(x&1 for x in loop))
    for x in path: cache[x]=c
    return c
def stayup_real(n,T):
    L=n.bit_length(); x=n
    for _ in range(L):
        x=T(x)
        if x<n: return False
    return True
def stayup_cyl(n,T):
    L=abs(n).bit_length(); x=n; m=0
    for j in range(1,L+1):
        m+=x&1; x=T(x)
        if 3**m<2**j: return False
    return True
print("theta=log_3 2=%.5f"%TH)
# 1. positive integers, d=1
for d,rng,label in [(1,range(0,60000),"positive integers"),(1,range(-60000,0),"negative integers"),(1091,range(0,200000),"3x+1091, a>0 (x=a/1091)"),(1091,range(-200000,0),"3x+1091, a<0")]:
    T=mk(d); cache={}
    tot=Counter(); su=Counter(); cycles=set(); ex={}
    for t in rng:
        a=(10*d)%144+144*t
        if a==0: continue
        n=4*a-d
        if n==0: continue
        ca=cyc(a,T,cache); cn=cyc(n,T,cache); cycles.add(ca); cycles.add(cn)
        same = ca==cn
        tot[same]+=1
        st = stayup_real(n,T) if n>0 else stayup_cyl(n,T)
        if st:
            su[same]+=1
            if not same and len(ex)<3: ex[a]=(n,ca[0],cn[0])
    print("==",label,": pairs",sum(tot.values()),"different cycles",tot[False],"| stay-up type",sum(su.values()),"different cycles",su[False])
    for c in sorted(cycles,key=lambda c:c[0]):
        rho=c[2]/c[1]
        print("   cycle min %d (x=%s) len %d odd %d rho=%.5f  sign(rho-theta)=%+d"%(c[0],("%d/%d"%(c[0],d) if d>1 else c[0]),c[1],c[2],rho,(rho>TH)-(rho<TH)))
    print("   examples (a: n, cycle(a), cycle(n)):",ex)
