# E8: calibration of "P(M | N) = 1/M per necklace" in the sparse regime, for M | D = 2^k - 3^m, gcd(k,m)=1.
import math, random, sys
from e4 import mitm
def is_prime(n):
    if n<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0: return n==p
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def rho(n):
    if n%2==0: return 2
    while True:
        c=random.randrange(1,n); x=y=2; d=1
        while d==1:
            x=(x*x+c)%n; y=(y*y+c)%n; y=(y*y+c)%n; d=math.gcd(abs(x-y),n)
        if d!=n: return d
def factor(n):
    if n==1: return []
    if is_prime(n): return [n]
    d=rho(n); return factor(d)+factor(n//d)
def divisors(n):
    ds=[1]
    from collections import Counter
    for p,e in Counter(factor(n)).items():
        ds=[d*p**j for d in ds for j in range(e+1)]
    return sorted(ds)
random.seed(7)
A=math.log2(3)
rows=[]; sumobs=0; sumexp=0; nzero=0; expzero=0; n=0
for m in range(3,25):
    for k in range(math.floor(m*A)-1, math.ceil(m*A)+2):
        if math.gcd(k,m)!=1 or k<=m: continue
        D=abs(2**k-3**m)
        if D==1: continue
        neck=math.comb(k,m)//k
        for M in divisors(D):
            lam=neck/M
            if not (0.02<=lam<=20): continue
            words,_=mitm(k,m,M)
            assert words%k==0
            obs=words//k
            rows.append((k,m,1 if 2**k>3**m else -1,M,M==D,lam,obs))
            sumobs+=obs; sumexp+=lam; n+=1
            nzero+= (obs==0); expzero+=math.exp(-lam)
for r in rows: print("k=%d m=%d sgn=%+d M=%d full=%s  expected=%.3f observed=%d"%r)
print("cases=%d  sum observed necklaces=%d  sum expected=%.2f ;  cases with none: observed %d, Poisson-expected %.1f"%(n,sumobs,sumexp,nzero,expzero))
# split: full modulus (M=D) vs proper divisors
for full in (True,False):
    rr=[r for r in rows if r[4]==full]
    print(" full=%s: cases=%d sum obs=%d sum exp=%.2f ; none: obs %d exp %.1f"%(full,len(rr),sum(r[6] for r in rr),sum(r[5] for r in rr),sum(1 for r in rr if r[6]==0),sum(math.exp(-r[5]) for r in rr)))
