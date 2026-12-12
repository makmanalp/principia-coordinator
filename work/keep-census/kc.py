import math, random
from math import comb
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
def it(x,m):
    for _ in range(m): x=T(x)
    return x
def grade(q): return (q.bit_length()-1)//20
P2=2**2132
IC=2**4096*196609
def arms(q):
    b=82+576*q; n=grade(q); m=20*n+6
    return b,it(b,m),it(9*b-1,m)
def keep(q,p2=P2):
    b,a,c=arms(q); return b<=p2*a or b<=p2*c
# 1. six
for q in [0,1,7,12345,2**70+3]:
    b=82+576*q
    assert it(b,6)==107+729*q and it(9*b-1,6)==935+6561*q
print("six ok")
# 4. Keep for grade<=106: sample
random.seed(1)
for n in [0,1,50,106]:
    for _ in range(20):
        q=random.randrange(2**(20*n),2**(20*n+20)) if n else random.randrange(1,2**20)
        assert keep(q)
print("grade<=106 samples all Keep")
# 2. construction: x=107+729q == 1/(2^L-3) mod 2^(20n), q=q0+2^(20n)
def cons(L,n,j=1):
    M=2**(20*n)
    x0=pow(2**L-3,-1,M)
    q0=((x0-107)*pow(729,-1,M))%M
    return q0+j*M
for L in [4]:
    first=None
    for n in range(107,260):
        q=cons(L,n)
        assert grade(q)==n
        if not keep(q):
            first=n;break
    if first is None:
        print("L",L,"no notKeep for n<260"); continue
    b,a,c=arms(cons(L,first))
    print("L",L,"first n with notKeep:",first,"log2 b=%.1f log2(b/a)=%.1f log2(b/c)=%.1f"%(math.log2(b),math.log2(b)-math.log2(a),math.log2(b)-math.log2(c)),
          "Inside-bound IC*max(a,c)<=b ?",IC*max(a,c)<=b, "b<IC?",b<IC)
# 3. binomial lower bound exponent (lgamma, log-sum dominated by first term region)
from math import lgamma,log
def l2c(m,k): return (lgamma(m+1)-lgamma(k+1)-lgamma(m-k+1))/log(2)
for n in [600,2000,20000,200000]:
    m=20*n
    kap=math.ceil((m-2132)/math.log2(3))+1
    top=max(kap,m//2)
    # sum >= max term; report max-term exponent (lower bound)
    print("n",n,"threshold frac %.4f"%(kap/m),"lower-bound exponent >= %.5f"%(l2c(m,top)/m))
p=math.log(2)/math.log(3)
print("H(log_3 2)=%.6f"%(-p*math.log2(p)-(1-p)*math.log2(1-p)))

ns=[n for n in range(179,206,5) if not keep(cons(4,n))]
print("L=4 notKeep for n in",ns[0],"..",ns[-1],"count",len(ns),"of",206-179)
q=cons(4,179); b,a,c=arms(q)
print("q mod 2^3580 = (13^-1 - 107)*729^-1; q = that + 2^3580; q%1000003 =",q%1000003,"b%576=",b%576, "a=",a if a<10**12 else "big", "c small?", c if c<10**12 else "big")
print("js notKeep (L=4,n=179):",[j for j in [1,2,3,1000,2**20-1] if not keep(cons(4,179,j))])
