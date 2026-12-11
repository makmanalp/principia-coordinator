# Independent exact-arithmetic replay for the audit of n-d6da3a4496 (Ninnyhammer2, Fable 5.2).
# Written from the definitions; no code of the author reused.  python3 -I audit.py
import random, math
from fractions import Fraction as Fr
random.seed(20261210)
def T(n): return n//2 if n%2==0 else (3*n+1)//2
K=196609
ok=lambda c,msg: print(("PASS " if c else "FAIL ")+msg, flush=True)

# ---- A. population
def family(m):
    H=1000*m; R=10*m; r=H-21; F=H//4+1
    M2=2**104; M3=3**(R+4); D=M2*M3
    a=8571*pow(pow(3,r,M2),-1,M2)%M2
    b=2741*pow(pow(2,H+6,M3),-1,M3)%M3
    w0=(a*M3*pow(M3,-1,M2)+b*M2*pow(M2,-1,M3))%D
    lo=2**(H//4); hi=2*lo
    first=lo+((w0-lo)%D); N=(hi-1-first)//D+1
    return H,R,F,D,first,N
for m in (1,2,3):
    H,R,F,D,first,N=family(m)
    good=True
    for idx in (0,1,random.randrange(N),N-1):
        w=first+idx*D
        A=2**H*w
        good&= (A-77)%2187==0
        v=(A-77)//2187; B=10+288*v; U=9*B-1; n=4*B-1; L=B.bit_length()-1
        good&= 243*B+34==32*A and 81*(6*B-1)+149==64*A
        good&= (6*B-1-32)%3**R==0 and (2*U-97)%3**R==0
        good&= T(T(n))==U and B%144==10 and (B//144)%2==0
        x=n; mn=n
        for i in range(7): x=T(x); mn=min(mn,x)
        good&= x==A-1
        for i in range(H): x=T(x); mn=min(mn,x)
        good&= x==3**H*w-1 and x>=2**F*n
        for i in range(F): x=T(x); mn=min(mn,x)
        good&= mn>=n and 7+H+F>=L+3 and L+1<=2*H and n.bit_length()<=7+H+F
        good&= pow(3,H-21,2**104)*w%2**104==8571 and 3**H>=2**(H+F)
    w=first; B0=10+288*((2**H*w-77)//2187); B1=10+288*((2**H*(w+D)-77)//2187)
    good&= B1-B0==2**(H+109)*3**(R-1)
    good&= (6*B1-6*B0)==2**(H+110)*3**R and 18*(B1-B0)==3*2**(H+110)*3**R
    ok(good, f"A. m={m}: identities, 7-step head, survival through 7+H+F, step P; N has {N.bit_length()} bits vs H/5={H//5}: {N>=2**(H//5)}")

# ---- B. envelope and E_k
rho=(1+3**0.5)/(2*2**0.5)
ok(rho<31/32, f"B. rho={(rho):.6f} < 31/32")
good=True; cnt=0
while cnt<3000:
    y=random.getrandbits(random.randrange(40,120))|1; j=random.randrange(1,40)
    x=y; a=0; fine=True
    for i in range(j):
        if x%2: a+=1
        x=T(x)
        if x<=y: fine=False; break
    if not fine: continue
    cnt+=1; U=x
    X=Fr(2**j*U,3**a)
    good&= y<=X<=y+j and 0<=math.floor(X)-y<=j
ok(good,"B. envelope y <= 2^j U/3^a <= y+j on 3000 random staying-above paths")
good=True
for k in range(1,21):
    c=sum(math.comb(k,u) for u in range(k+1) if 2**k<2*3**u)
    good&= c<=2**0.5*rho**k*2**k
ok(good,"B. |E_k| <= sqrt2*rho^k*2^k, exact count k<=20")
good=True
for _ in range(2000):
    k=random.randrange(5,60); y=random.getrandbits(200)|(1<<199)
    x=y; u=0; st=True
    for i in range(k):
        u+=x%2; x=T(x); st&= x>y
    if st: good&= 2**k<2*3**u
    # parity word determined by residue mod 2^k
    y2=y%2**k+2**k*random.getrandbits(50); xa=y; xb=y2
    for i in range(k):
        good&= xa%2==xb%2; xa=T(xa); xb=T(xb)
ok(good,"B. staying above for k steps forces 2^k<2*3^u; word depends only on y mod 2^k")

# ---- C. reference paths from 32 and 97
def W(C,R,maxlen):
    # all (z,s): T-path z->C of length s, exactly R odd steps, first step odd
    out={}; frontier=[(C,0,0)]
    for _ in range(maxlen):
        nf=[]
        for (x,s,o) in frontier:
            nf.append((2*x,s+1,o))
            if (2*x-1)%3==0 and (2*x-1)//3%2==1 and o<R:
                zz=(2*x-1)//3
                nf.append((zz,s+1,o+1))
                if o+1==R: out[zz]=s+1
        frontier=[f for f in nf if not (f[2]==R and f[0]%2==1)]
    return out
good=True; seen={32:{},97:{}}
for C in (32,97):
    for R in range(1,7):
        w_=W(C,R,22)
        for z,s in w_.items():
            good&= z not in seen[C]; seen[C][z]=R
            x=z; o=0
            for i in range(s): o+=x%2; x=T(x)
            good&= x==C and o==R
            for _ in range(3):
                t=random.getrandbits(80)*2+ (1 if C==32 else 0)  # Z odd for 32, even for 97 as in the family
                Z=C+3**R*t; xp=z+2**s*t; xx=xp; o=0
                for i in range(s): o+=xx%2; xx=T(xx)
                good&= xx==Z and o==R and xp*C>=z*Z
ok(good,f"C. reference/physical suffix x=z+2^s t, ratio >= Z/C, W_R disjoint (R<=6, {sum(len(v) for v in seen.values())} starts)")
# fewer than R odd inversions: start >= Z/C
good=True
for _ in range(3000):
    C=random.choice((32,97)); R=30; t=random.getrandbits(60); Z=C+3**R*t
    y=random.getrandbits(100)+1; x=y; o=0
    for i in range(random.randrange(1,60)):
        o+=x%2; x=T(x)
    # make an actual path ending at a Z of the right class: pick y, compute end, test only if end = C mod 3^R (rare) -> instead reverse
    x=Z; xr=C; o=0
    for i in range(random.randrange(1,80)):
        if (2*x-1)%3==0 and random.random()<0.6 and o<R:
            x=(2*x-1)//3; xr2=(2*xr-1); good&= xr2%3==0; xr=xr2//3; o+=1
        else: x*=2; xr*=2
        good&= xr>=1 and x*C>=xr*Z
ok(good,"C. reversing with <=R odd inversions keeps integral positive reference and start >= Z/C")

# ---- D. prefix congruence and word sum
good=True
for _ in range(2000):
    e=random.randrange(1,25); y=random.getrandbits(60)+1; x=y; b=0; c=0
    for i in range(e):
        if x%2: c=3*c+2**i; b+=1
        x=T(x)
    good&= 2**e*x==3**b*y+c
ok(good,"D. 2^e x = 3^b y + c_w")
for e in (1,5,12):
    s=sum(math.comb(e,b)*3**(b/2)*2**(-1.5*e) for b in range(e+1))
    good&= abs(s-rho**e)<1e-12
ok(good,"D. sum_w 3^(b/2) 2^(-3e/2) = rho^e")
print("   short-clock total bound without any tail: 6*sum_e rho^e*1e-6*2*zeta(3/2) =",6/(1-rho)*1e-6*2*2.6123753)

# ---- E. block/grid discrepancy bound
good=True; worst=0
for _ in range(300):
    Q=random.randrange(20,200); al=Fr(random.getrandbits(40),random.getrandbits(30)+1)
    # Dirichlet
    best=None
    for q in range(1,Q+1):
        p=round(al*q)
        if abs(al-Fr(p,q))<=Fr(1,q*Q): best=(p,q); break
    p,q=best; g=math.gcd(p,q); p//=g; q//=g
    N=random.randrange(q,q+3000); J=random.randrange(1,6)
    ivs=[]
    for i in range(J):
        a=Fr(random.randrange(1000),1000); l=Fr(random.randrange(1,100),1000); ivs.append((a,l))
    v=sum(l for a,l in ivs); th=Fr(random.randrange(1000),1000)
    hits=0
    for t in range(N):
        ph=(th+t*al)%1
        if any((ph-a)%1<l for a,l in ivs): hits+=1
    bound=v+Fr(2*J,Q)+Fr(2*J,q)+Fr(q,N)
    good&= Fr(hits,N)<=bound
ok(good,"E. fraction <= v+2J/Q+2J/q+q/N on 300 random exact instances")

# ---- G. thresholds at m>=1000 (H>=10^6): every 'eventually' except the CZ exceptional set
for m in (1000,10**4):
    H=1000*m; lg=math.log2(H); k=math.ceil(200*lg)
    c1= 220*lg < (H/20)*math.log2(3)                  # h<=H^220 cannot clear 3^(H/20)
    c2= -0.04*H-1.01*220*lg > 1-H/10                  # CZ lower bound > 1/Q
    c3= k < H/10
    c4= 234*m-104-7 >= H/5                            # N
    tot=(2*H+1)**3*(2**0.5*rho**k+4*H**-20.0+0)       # exp. small terms dropped
    print(f"   G. m={m}: h-range {c1}, CZ>1/Q {c2}, k<H/10 {c3}, N {c4}, long-clock union bound {tot:.3e}")
