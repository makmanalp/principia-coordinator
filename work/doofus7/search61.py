import sys; sys.path.insert(0,"<repo>/work/doofus7")
import math,json
from data import *
N=int(sys.argv[1]); B0=int(sys.argv[2]); cap=float(sys.argv[3]); e3=int(sys.argv[4])  # v3(B-B0) on the cylinder
def v(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e
gates=set((S,C,'I:'+nm) for S,C,nm in INT)|set((S,C,'D') for S,C,nm in DIR)|set((S,C,'V:'+nm) for S,C,nm in VIRT)
REP={-1:-1,-5:-10,-7:-10,-10:-10}
for x in [-17,-25,-37,-55,-82,-41,-61,-91,-136,-68,-34]: REP[x]=-136
LAP={-1:(1,1),-10:(3,2),-136:(11,7)}
memo={-1:(-1,0,0),-10:(-10,0,0),-136:(-136,0,0)}
def tc(x):
    path=[]
    while x not in memo:
        path.append(x); x=x//2 if x%2==0 else (3*x+1)//2
    rep,n,o=memo[x]
    for y in reversed(path):
        n+=1; o+=y%2; memo[y]=(rep,n,o)
    return memo[path[0]] if path else memo[x]
def pair(a,b,A,Bb):
    if A[0]!=a[0] or Bb[0]!=b[0]: return None
    L1,o1=LAP[a[0]]; L2,o2=LAP[b[0]]
    n1,s1=A[1]-a[1],A[2]-a[2]; n2,s2=Bb[1]-b[1],Bb[2]-b[2]
    det=-L1*o2+L2*o1; r1,r2=n2-n1,s2-s1
    if det==0:
        if r1%L1 or r2%o1 or r1//L1!=r2//o1: return None
        return n1,s1,True
    dm=(r1*(-o2)+L2*r2); dm2=(L1*r2-o1*r1)
    if dm%det or dm2%det: return None
    m=dm//det
    return n1+m*L1,s1+m*o1,False
lg=math.log2(3)
a=tc(B0); b=tc(9*B0-1)
print('B0',B0,a,'9B0-1',9*B0-1,b,'gates',len(gates),flush=True)
res=[]
for S,C,kind in sorted(gates):
    g=math.gcd(S,2304)
    if (C-2098)%g: continue
    b3=v(S,3); M=S//g*2304
    c=C
    while c%2304!=2098: c+=S
    c0=c%M-M
    for t in range(N):
        hp=(c0-82)//288
        if hp%32768!=20871:
            r=pair(a,b,tc(c0),tc(9*c0-1))
            if r:
                n,s,free=r
                smax=e3-b3
                if free:
                    L1,o1=LAP[a[0]]
                    m=max(0,-(-(s-smax)//o1)); n-=m*L1; s-=m*o1
                if s<=smax and n-s*lg<cap: res.append((round(n-s*lg,2),c0,n,s,free,kind,S,C,b3,v(S,2)))
        c0-=M
res.sort()
print('cells',len(res))
for x in res[:25]: print('  ',x)
json.dump(res,open('cells61_%d.json'%B0,'w'))
