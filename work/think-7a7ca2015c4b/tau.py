# exact replay for think-7a7ca2015c4b.  Q = parity-vector map, T = shortcut map on Z_(2) (rationals, odd denominator)
from fractions import Fraction as F
from itertools import product
def par(x): return x.numerator & 1
def T(x): return (3*x+1)/2 if par(x) else x/2
def A(x): return 4*x-1
def pref(x,k):
    o=[]
    for _ in range(k): o.append(par(x)); x=T(x)
    return tuple(o),x
def fate(x,lim=100000):
    seen={}
    i=0
    while x not in seen:
        seen[x]=i; x=T(x); i+=1
        if i>lim: return None
    cyc=[y for y,j in seen.items() if j>=seen[x]]
    return min(cyc,key=abs), len(cyc), sum(par(y) for y in cyc)
print("== 1. chain joining the known integer cycles")
for x in [F(1),F(0),F(-1),F(-5),F(1,9),F(-1,3),F(-21)]:
    print(" x=%s parity20=%s fate(min,len,odd)=%s | A(x)=%s parity20=%s fate=%s"%(x,''.join(map(str,pref(x,20)[0])),fate(x),A(x),''.join(map(str,pref(A(x),20)[0])),fate(A(x))))
print("== 2. tau(p)=11.Q(9x-1), cylinder similarity: check prefix k of x determines prefix k+2 of A(x)")
import random
random.seed(1)
ok=True
for _ in range(2000):
    k=random.randint(1,30); x=F(random.randint(-10**12,10**12),3**random.randint(0,5)); y=x+2**k*F(random.randint(-10**9,10**9),3**random.randint(0,3))
    px=pref(x,k+1)[0]; py=pref(y,k+1)[0]
    ax=pref(A(x),k+3)[0]; ay=pref(A(y),k+3)[0]
    same=px[:k]==py[:k]
    if not(same and ax[:2]==(1,1) and ax[:k+2]==ay[:k+2] and ((px[k]==py[k])==(ax[k+2]==ay[k+2]))): ok=False
print(" similarity check (2000 random pairs):",ok)
print("== 3. sections: after prefix u (|u|=k, m ones), x=(2^k y - c)/3^m; T^(k)(9x-1) = 3^e y + r")
def section(u):
    k=len(u)
    # inverse branch: x = (2^k y - c)/3^m  as affine (a,b): x=a*y+b
    a,b=F(1),F(0)   # T^k x = a x + b
    for bit in u:
        if bit: a,b=a*3/2,(3*b+1)/2
        else: a,b=a/2,b/2
    # x = (y-b)/a ; x0 = x at y=0
    x0=-b/a
    v,_=pref(9*x0-1,k)   # parity prefix of 9x-1 (depends only on u)
    c,d=F(1),F(0)
    for bit in v:
        if bit: c,d=c*3/2,(3*d+1)/2
        else: c,d=c/2,d/2
    # T^k(9x-1) = c*(9x-1)+d = c*9*(y-b)/a - c + d
    slope=9*c/a; r=-9*c*b/a-c+d
    return slope,r,v
for k in range(1,17):
    secs=set(); es=set(); su=set(); n_su=0
    for u in product((0,1),repeat=k):
        s,r,v=section(u); secs.add((s,r)); es.add(s)
        # stay-up prefix: 3^m_j > 2^j for all j<=k
        m=0; good=True
        for j,bit in enumerate(u,1):
            m+=bit
            if 3**m<2**j: good=False;break
        if good: su.add((s,r)); n_su+=1
    print(" k=%2d prefixes=%6d distinct sections=%6d distinct slopes=%3d | stay-up prefixes=%5d distinct sections=%5d"%(k,2**k,len(secs),len(es),n_su,len(su)))
s,r,v=section((0,)*6); print(" u=0^6: slope",s,"r",r,"v",v)
