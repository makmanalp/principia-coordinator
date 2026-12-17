# E4: meet-in-the-middle for N_w = 0 mod M (M | D), all C(k,m) words w in {0,1}^k with m ones.
# N_{uv} = N_u + 3^{-m_u} 2^{k_u} N_v  (mod M)   [N normalised with leading 3^{m-1}; here use Z-form below]
# Z-form: define F(w) = sum_i 3^{-i} 2^{a_i}  (so N = 3^{m-1} F).  F(uv) = F(u) + 3^{-m_u} 2^{k_u} F(v).
import math, sys, time
from itertools import combinations
from collections import Counter
def Flist(L, j, M, inv3):
    out=[]
    p2=[pow(2,a,M) for a in range(L)]
    p3=[pow(inv3,i,M) for i in range(j+1)]
    for pos in combinations(range(L), j):
        s=0
        for i,a in enumerate(pos): s+=p3[i]*p2[a]
        out.append(s%M)
    return out
def mitm(k,m,M):
    inv3=pow(3,-1,M); ku=k//2; kv=k-ku; total=0; work=0
    for mu in range(max(0,m-kv), min(ku,m)+1):
        mv=m-mu
        left=Counter(Flist(ku,mu,M,inv3))
        c=(pow(inv3,mu,M)*pow(2,ku,M))%M
        for f in Flist(kv,mv,M,inv3):
            total+=left.get((-c*f)%M,0)
        work+=math.comb(ku,mu)+math.comb(kv,mv)
    return total,work
def brute(k,m,M):
    inv3=pow(3,-1,M)
    return sum(1 for f in Flist(k,m,M,inv3) if f==0)
if __name__=="__main__":
    for (k,m) in [(11,7),(12,7),(16,10),(22,14)]:
        D=abs(2**k-3**m)
        for M in sorted({D}|{d for d in range(5,400) if D%d==0}):
            a,w=mitm(k,m,M); b=brute(k,m,M); assert a==b,(k,m,M,a,b)
    print("MITM == brute force on validation cases")
    for (k,m) in [(27,17),(35,22),(40,25),(46,29)]:
        D=abs(2**k-3**m); t=time.time()
        a,w=mitm(k,m,D)
        print("k=%d m=%d D=%d words C(k,m)=%.3e (2^%.1f)  list entries=%.3e (2^%.1f)  solutions N=0 mod D: %d   [%.0fs]"%(k,m,D,math.comb(k,m),math.log2(math.comb(k,m)),w,math.log2(w),a,time.time()-t),flush=True)
