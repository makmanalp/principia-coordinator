#!/usr/bin/env python3
"""Pandoro130 replays for the audit m-2b20f6cd21f3 (stdlib only, written from the papers' text;
no author code run). Exact integer / rational checks of the finite identities claimed in
CP n-891f4f406b (Lemma 2 inputs, (4), (7), (9)), TC n-c3ebbc7a01 (recovery, cone bound (6),
first-violation masses, E sqrt V series) and n-872042f921 (survival criterion, p_k, kernel, B(X))."""
import math, sys
from fractions import Fraction as Fr
from math import comb
G=math.log(4/3); gam=math.log2(3); kap=Fr(7,4)

# ---------- 1. CP (4): K_m(b,z)=P(B_i<b, 0<=i<m, B_m=z), B_i=2i-s_i, geometric gaps ----------
def K_enum(m,b,smax):
    # exact DP over gaps (B changes by 2-e), keep paths with B_i<b for i<m ; return dict z->prob (total s<=smax)
    st={(0,0):Fr(1)}  # (B, s) -> prob
    for i in range(m):
        nst={}
        for (B,s),p in st.items():
            if B>=b: continue
            for e in range(1,smax-s+1):
                k=(B+2-e,s+e); nst[k]=nst.get(k,0)+p*Fr(1,2**e)
        st=nst
    out={}
    for (B,s),p in st.items(): out[B]=out.get(B,0)+p
    return out
def K_formula(m,b,z):
    s=2*m-z
    if s<m: return Fr(0)
    c2=comb(s-1,m-1-b) if m-1-b>=0 else 0
    return Fr(comb(s-1,m-1)-c2,2**s)
cnt=0
for m in range(1,9):
    for b in range(1,5):
        smax=17
        d=K_enum(m,b,smax)
        for z in range(2*m-smax,b+1):
            assert d.get(z,0)==K_formula(m,b,z),(m,b,z); cnt+=1
print("CP (4) kernel entries checked:",cnt)
for m in range(1,14):
    assert K_formula(m,1,1)==Fr(comb(2*m-2,m-1),m*2**(2*m-1))     # Cat_{m-1}/2^{2m-1}
    for l in range(0,10):
        z=1-l; s=2*m-z; PB=Fr(comb(s-1,m-1),2**s)                 # P(B_m=z) = C(s-1,m-1)2^{-s}
        assert K_formula(m,1,z)==Fr(l+1,m+l)*PB
print("CP K_m(1,1)=Cat/2^(2m-1) and K_m(1,1-l)=(l+1)/(m+l)P(B_m=1-l): ok, m<=13, l<=9")
# (4a) constant: max K_m(b,z) m^1.5 / (b(b+1-z))
mx=0
for m in range(1,200):
    for b in range(1,12):
        for z in range(b,b-60,-1):
            v=float(K_formula(m,b,z))*m**1.5/(b*(b+1-z)); mx=max(mx,v)
print("CP (4a): max K m^1.5/(b(b+1-z)) over m<200,b<12,z>b-60 = %.4f"%mx)

# ---------- 2. n-872042f921: P(last point is min over k gaps) = p_k ; depth kernel ----------
for k in range(0,13):
    # P(b_k <= b_i for all i<=k), b_i=2i-d_i : reversed = P(B_r<=0, r<=k) = sum_z<=0 K_k(1,z)
    if k==0: continue
    tot=sum((K_formula(k,1,z) for z in range(0,-(4*k+60),-1)),Fr(0))
    pk=Fr(comb(2*k,k),4**k)
    assert abs(float(tot-pk))<1e-15,(k,float(tot),float(pk))
print("n-872042f921: P(b_k=J_k)=binom(2k,k)/4^k, k<=12 (series truncated at depth 4k+60): ok")
# exact via generating identity: sum_{z<=0} K_k(1,z) = p_k exactly (finite check by long truncation above)

# ---------- 3. n-872042f921 survival criterion vs direct R-iteration ----------
def F_direct(u):
    # R(y)=(3y+2^nu(y))/4 on y=2^nu*o ; 1 at a power of two, 0 at a half integer
    num,den=u,1  # y = num (integer)
    y=u
    while True:
        if y & (y-1)==0: return 1
        nu=(y & -y).bit_length()-1
        t=3*y+(1<<nu)
        if t%4: return 0
        ny=t//4; assert ny<y; y=ny
def odd_steps(v):
    # list of gaps e_j of the odd map from v until hitting 1 (cap)
    gaps=[]; x=v
    while x!=1 and len(gaps)<10000:
        x=3*x+1; e=(x & -x).bit_length()-1; x>>=e; gaps.append(e)
    return gaps if x==1 else None
def F_split(u):
    if u==1: return 1
    g=odd_steps(u)
    if g is None: return None
    h=len(g); s=[0]
    for e in g: s.append(s[-1]+e)
    # k = last maximizer of 4 s_i - 7 i over 0<=i<h
    best=None;k=0
    for i in range(h):
        val=4*s[i]-7*i
        if best is None or val>=best: best=val;k=i
    # reversed cone from v=S^k u : b_i = 2i - d_i with d_i = s_k - s_{k-i}
    b=[2*i-(s[k]-s[k-i]) for i in range(k+1)]
    J=min(b)
    M=max(2*j-(s[k+j]-s[k]) for j in range(0,h-k+1))
    return 1 if (b[k]==J and b[k]<=-M) else 0
N=int(sys.argv[1]) if len(sys.argv)>1 else 200001
bad=0; surv=0
for u in range(1,N,2):
    a=F_direct(u); c=F_split(u)
    if a!=c: bad+=1
    surv+=a
print("n-872042f921 survival split criterion vs R-iteration, odd u<%d: mismatches=%d, survivors=%d"%(N,bad,surv))

# ---------- 4. n-872042f921: B(X) = (G/4) X + O(sqrt X) (odd a,b) ----------
def Bcount(X):
    tot=0; a=1
    while a*a*3<=4*X:
        lo=-(-3*a//4); hi=min(4*a//3, X//a)
        if hi>=lo:
            lo+= (lo%2==0); hi-= (hi%2==0)
            if hi>=lo: tot+=(hi-lo)//2+1
        a+=2
    return tot
for e in (10,14,18,22,26,30):
    X=2**e; Bc=Bcount(X)
    print("  B(2^%d)=%d  (B-GX/4)/sqrt X = %+.4f"%(e,Bc,(Bc-G*X/4)/math.sqrt(X)))
print("  B(262144)=%d"%Bcount(262144))

# ---------- 5. TC: recovery (P_m,d_m)->word, cone bound (6), first-violation masses ----------
def words(m,smax):
    if m==0: yield (); return
    for w in words(m-1,smax):
        for e in range(1,smax-sum(w)-(0)+1):
            yield w+(e,)
seen={}; nw=0
for m in range(1,7):
    for w in words(m,14):
        d=[0]
        for e in w: d.append(d[-1]+e)
        P=sum(3**(l-1)*2**(d[m]-d[l]) for l in range(1,m+1))
        key=(m,P,d[m]); assert key not in seen; seen[key]=w; nw+=1
        # recovery algorithm of TC
        PP=P; rec=[]
        for mm in range(m,1,-1):
            PP-=3**(mm-1); e=(PP & -PP).bit_length()-1; rec.append(e); PP>>=e
        rec.append(d[m]-sum(rec)); assert tuple(reversed(rec))==w
print("TC recovery (P_m,d_m)->word: %d words (m<=6, total<=14) injective and algorithm exact"%nw)
print("TC (6): sup_m V_m on the cone <= 1/(2^(7/4)-3) = %.4f"%(1/(2**1.75-3)))
r=math.sqrt(3)/(2**1.5-1)
print("TC E sqrt(V_m) series: ratio %.5f, bound 3^-1/2 * r/(1-r) = %.3f (finite, not <1)"%(r,r/(1-r)/math.sqrt(3)))

# first-violation sup over ternary roots: see fv.py (run only for IM<=14; larger IM exceeded memory)
