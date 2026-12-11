# centre h*=-2/3 of the even family H1: h=(2^k u-2)/3, B=82+288h=-110+3*2^(k+5)u
import sys, random
from collections import Counter, defaultdict
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def orbit(n,steps):
    o=[n]
    for _ in range(steps): n=T(n); o.append(n)
    return o
def B(k,u):
    g=(1<<k)*u; assert g%3==2; return 82+288*((g-2)//3)
D=int(sys.argv[1]) if len(sys.argv)>1 else 60
random.seed(1)
# regime check
cyc=orbit(-110,40); cy2=orbit(-991,60)
bad=0
for k in range(43,70):
    for u in range(1,200,2):
        if ((1<<k)*u)%3!=2: continue
        b=B(k,u); n=k+5
        ob=orbit(b,n); ou=orbit(9*b-1,n)
        oL=sum(1 for x in orbit(-110,n)[:-1] if x%2); oU=sum(1 for x in orbit(-991,n)[:-1] if x%2)
        zL=orbit(-110,n)[-1]; zU=orbit(-991,n)[-1]
        if ob[-1]!=3**(1+oL)*u+zL or ou[-1]!=3**(3+oU)*u+zU: bad+=1
print("regime formula failures:",bad)
print("k%11 : (a'-a, z, z') ->  Y = 3^(a'-a) X + e")
typ={}
for k in range(43,54):
    n=k+5
    oL=sum(1 for x in orbit(-110,n)[:-1] if x%2); oU=sum(1 for x in orbit(-991,n)[:-1] if x%2)
    zL=orbit(-110,n)[-1]; zU=orbit(-991,n)[-1]; d=2+oU-oL
    e= zU-3**d*zL if d>=0 else None
    typ[k%11]=(d,zL,zU,e); print(k%11,d,zL,zU,"e=",e)
# experiment 1+2
J=8
res=defaultdict(Counter); hj=Counter()
for k in range(44,44+44):
    us=[u for u in (random.randrange(1,1<<40)|1 for _ in range(600)) if ((1<<k)*u)%3==2][:150]
    for u in us:
        b=B(k,u); n=k+5+D
        ob=orbit(b,n); ou=orbit(9*b-1,n)
        fused=any(ob[i]==ou[i] and ob[i]>2 for i in range(k+5,n+1))
        r=res[k%11]; r['n']+=1
        if fused: r['fused']+=1; continue
        sb=set(ob[k+5:]); su=set(ou[k+5:]); paid=False
        for j in range(1,J+1):
            kk=k-2*j; c=B(kk,u)
            oc=orbit(c,kk+5+D)[kk+5:]; 
            if not any(x in sb and x>2 for x in oc): continue
            ov=orbit(9*c-1,kk+5+D)[kk+5:]
            if any(x in su and x>2 for x in ov): paid=True; hj[j]+=1; break
        if paid: r['helper']+=1
print("D=",D,"per k%11: n fused helper-paid")
tot=Counter()
for m in sorted(res): print(m,typ[m][0],dict(res[m])); tot.update(res[m])
print("total",dict(tot),"helper shift j histogram",dict(hj))
