"""Duet Fugue: N_AB = sum_C ceil(1e6 m_B(C)^-t) sum_y T_AB(C,y)^(p+1), t=p/2 (n-bc4f34192c §3 definitions)."""
import pickle, sys, time
from array import array
from collections import Counter, defaultdict
from math import isqrt
p=int(sys.argv[1]); pairs=sys.argv[2].split(",")   # e.g. 55,57,75
q=p+1
fib={5:pickle.load(open("fib5.pkl","rb")),7:pickle.load(open("fib7.pkl","rb"))}
def iroot_ceil(x,k):
    if x==0: return 0
    r=int(round(x**(1.0/k))) if x<10**300 else int(x**(1.0/k))
    while r**k<x: r+=1
    while r>0 and (r-1)**k>=x: r-=1
    return r
def ceil_sqrt_frac(a,b):  # smallest n with n*n*b >= a
    n=isqrt(a//b)
    while n*n*b<a: n+=1
    while n>0 and (n-1)*(n-1)*b>=a: n-=1
    return n
def Lweights(A):
    Bz=[0]*59049
    for s,z,_ in fib[A]:
        Bz[z]+=ceil_sqrt_frac(10**12*s**(p+2),1)       # ceil(1e6 s^(1+t))
    return [iroot_ceil(10**(3*p-3)*b,p+1) for b in Bz]
NF=59049; NB=32*NF; MASK=(1<<NB)-1
def packs(L):
    rows=[L[i*243:(i+1)*243] for i in range(243)]
    P=[]
    for d1 in range(243):
        a=array('I')
        for r in rows: a.extend(r[243-d1:]+r[:243-d1] if d1 else r)
        P.append(int.from_bytes(a.tobytes(),'little'))
    return P
def rot(x,k):
    k%=NB
    return ((x<<k)|(x>>(NB-k)))&MASK if k else x
res={}
for pr in pairs:
    A,B=int(pr[0]),int(pr[1])
    t0=time.time()
    L=Lweights(A); P=packs(L)
    cls=defaultdict(int)
    for s,z,ds in fib[B]:
        f=ds[0]; f0,f1=divmod(f,243)
        norm=tuple(sorted((((x//243-f0)%243)*243+((x%243-f1)%243)) for x in ds))
        cls[norm]+=ceil_sqrt_frac(10**12,s**p)          # ceil(1e6 s^-t)
    N=0
    for norm,w in cls.items():
        T=0
        for x in norm:
            d0,d1=divmod(x,243)
            T+=rot(P[d1],32*243*d0)
        a=array('I'); a.frombytes(T.to_bytes(NB//8,'little'))
        S=sum(c*v**q for v,c in Counter(a).items())
        N+=w*S
    res[pr]=N
    print("p=%d t=%s pair %s: classes=%d maxL=%d N=%d (%.0fs)"%(p,p/2,pr,len(cls),max(L),N,time.time()-t0),flush=True)
