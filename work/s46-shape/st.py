# Stopping time of the n-9c2d1d1cdc family (m = -1 mod 2^(K+1), m = 1 mod 3^(K+1)) under plain shortcut walks,
# world 1, and the same congruence family in world 5 (m = -5 mod 2^(K+1), m = 5 mod 3^(K+1), 5 !| m).
from math import log2
def T(n,q=1): return n//2 if n%2==0 else (3*n+q)//2
def crt(K,q):
    A,B=2**(K+1),3**(K+1)
    # m = -q mod A, m = q mod B
    t=((q-(-q)%A)*pow(A,-1,B))%B
    m=(-q)%A+A*t
    assert m%A==(-q)%A and m%B==q%B
    return m,A*B
def stop(m,q,cap=20000):
    x=m;mx=m
    for k in range(1,cap):
        x=T(x,q); mx=max(mx,x)
        if x<m: return k,mx
    return None,mx
for q in (1,5):
    print("world",q)
    for K in range(1,25,2):
        m0,M=crt(K,q)
        res=[]
        for i in range(0,40):
            m=m0+i*M
            if m<=7*q or (q>1 and m%q==0): continue
            k,mx=stop(m,q)
            res.append((k,mx,m))
        ks=[r[0] for r in res]
        none=sum(1 for k in ks if k is None)
        fin=[k for k in ks if k is not None]
        lg=log2(res[0][2])
        print(K,"n=%d"%len(res),"log2(m0)=%.1f"%lg,"stop min/max=%s/%s"%(min(fin) if fin else None,max(fin) if fin else None),"never(<1e5 steps)=%d"%none,
              "max excursion bits=%.1f"%max(log2(r[1]) for r in res if r[0] is not None) if fin else "")
