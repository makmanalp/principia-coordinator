#!/usr/bin/env python3
"""Note n-a39c4aa8e8, independent exact checks (stdlib only). Dingus52.
(i) E(x), E(y) on Z/256 exactly; y^4 > 3x^4; M; d_*; cost per w.
(ii) formula (4): starting residue of a 4L word from its four blocks, brute force L=2,3,4.
(iii) P(v) <= L 2^H/3 and H >= L on all words L<=12.
(iv) two-weight bound (5) for the (1,1,-1,-1) congruence, exact integers, L=8..11, all cuts t.
"""
from fractions import Fraction as F
from math import log2, log
import sys
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def J(r,k):
    c=0
    for _ in range(k):
        c+=r&1; r=T(r)
    return c
J8=[J(r,8) for r in range(256)]
def E_int(p,q):
    # weights w(r)=p^J q^(8-J) (integers); E = sum_s (w*w)(s)^2 / q^32
    w=[p**j*q**(8-j) for j in J8]
    tot=0
    for s in range(256):
        c=0
        for r in range(256): c+=w[r]*w[(s-r)&255]
        tot+=c*c
    return tot, q**32
x=F(14731,10000); y=F(193871,100000)
print("x=%s y=%s"%(x,y))
print("y^4-3x^4 =", float(y**4-3*x**4), "exact sign positive:", y**4>3*x**4)
Ex_n,Ex_d=E_int(14731,10000); Ey_n,Ey_d=E_int(193871,100000)
lEx=log2(Ex_n)-log2(Ex_d); lEy=log2(Ey_n)-log2(Ey_d)
print("log2 E(x) = %.12f  log2 E(y) = %.12f"%(lEx,lEy))
print("E(1) =",E_int(1,1)[0],"(= 2^24:",2**24,")")
a=1+lEx/8; b=lEy/8
print("log2(2E(x)^(1/8)) = %.12f ; log2(E(y)^(1/8)) = %.12f ; max attained by %s"%(a,b,"x-branch" if a>b else "y-branch"))
lM=max(a,b); l3x=log(float(x))/log(3)
d=(lM-4*l3x-1)/3
print("d_* = %.12f   (note claims [0.9384843416,0.9384843417])"%d)
print("1+log_3 x = %.6f (<1.36 claimed)"%(1+l3x))
# Cauchy-Schwarz floor: E >= (1+z)^32/256
for nm,z,lE in (("x",x,lEx),("y",y,lEy)):
    fl=32*log2(1+float(z))-8
    print("flatness %s: log2E - log2((1+z)^32/256) = %.6e"%(nm,lE-fl))
H=lambda p:-p*log2(p)-(1-p)*log2(1-p)
al=log(2)/log(3)
print("ideal 'random' exponent (4H(alpha)-1)/3 = %.6f ; binomial H(alpha) = %.6f"%((4*H(al)-1)/3,H(al)))
# what the method would give with the same E-flatness but no height loss (x free): min over z
best=min(((4*log2(1+z/1000)-4*log(z/1000)/log(3)-1)/3,z/1000) for z in range(1001,3000))
print("flat-E, single-weight optimum (no 3^b charge): d=%.6f at z=%.3f"%best)
# (ii) formula (4)
def word(n,k):
    v=[]
    for _ in range(k):
        v.append(n&1); n=T(n)
    return v
def P(v):
    s=0; L=len(v)
    for i in range(L):
        if v[i]: s+=2**i*3**sum(v[i+1:])
    return s
for L in (2,3,4):
    N=2**(4*L); bad=0
    for n in range(N):
        v=word(n,4*L); blocks=[v[j*L:(j+1)*L] for j in range(4)]
        K=0; acc=F(0)
        for j in range(4):
            K+=sum(blocks[j]); m=(4-j)*L   # m_j=(5-j)L with j=1..4
            inv=pow(3,-K,2**m)
            acc-=F(inv*P(blocks[j]),2**m)
        if (acc-F(n,N)).denominator!=1: bad+=1
    print("formula (4): L=%d, %d residues, mismatches=%d"%(L,N,bad))
# also each block: residue = -3^{-b}P mod 2^L and map (3^b n+P)/2^L
bad=0
for L in range(1,13):
    for n in range(2**L):
        v=word(n,L); b=sum(v); p=P(v)
        if (-pow(3,-b,2**L)*p-n)%2**L: bad+=1
        m=n
        for _ in range(L): m=T(m)
        if m*2**L!=3**b*n+p: bad+=1
        # (iii) cut
        best=max(range(L+1),key=lambda t:(2**t*3**sum(v[t:]),-t))
        Hh=2**best*3**sum(v[best:])
        if Hh<2**L or 3*p>L*Hh: bad+=1
print("block residue/affine map/height bound P<=L2^H/3, H>=L on all words L<=12: violations=%d"%bad)
# (iv) two-weight energy: sum over quadruples n1+n2=n3+n4 mod 2^L of product weights, vs E(x)^(t/8)E(y)^((L-t)/8)
px,qx=14731,10000; py,qy=193871,100000
for L in (8,9,10,11):
    N=2**L; words=[word(n,L) for n in range(N)]
    worst=0
    for t in range(L+1):
        # integer weights scaled: x^a y^b * qx^t qy^(L-t)
        w=[px**sum(v[:t])*qx**(t-sum(v[:t]))*py**sum(v[t:])*qy**(L-t-sum(v[t:])) for v in words]
        A=[0]*N
        for r in range(N):
            wr=w[r]
            for s in range(N): A[(r+s)&(N-1)]+=wr*w[s]
        en=sum(a*a for a in A)
        lg=log2(en)-4*(t*log2(qx)+(L-t)*log2(qy))
        bound=lEx*t/8+lEy*(L-t)/8
        worst=max(worst,lg-bound)
        if L==8 and t in (0,8): print("  L=8 t=%d: log2 energy %.9f vs bound %.9f"%(t,lg,bound))
    print("two-weight (5), coeffs (1,1,-1,-1), L=%d: max_t log2(energy/bound) = %.4f (C<=2^14 allowed)"%(L,worst))
    sys.stdout.flush()
