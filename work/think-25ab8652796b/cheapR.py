"""Terminal R moves whose helper is MARKED but cheap (152*b < 38, i.e. b < 1/4).
State (x,a) with value a(r+1)+x; R needs value = 8 mod 81; helper z=(x+1)/9, b=a/9.
Enumerate helpers (z,b), 1/9 <= b < 1/4, and classify x = 9z-1 by attractor label."""
from fractions import Fraction as Q
from collections import Counter
import sys
A=S='/private/tmp/claude-501/s/990722999094/scratchpad/numpty/arch/'
marks=[tuple(map(int,l.split())) for l in open(A+'mask.txt')]
MK=[(m&-m,m//(m&-m),r) for m,r in marks]
U=[int(l.split()[2]) for l in open(A+'mixed-cover-0-15-refined-2-160000.tsv') if l[0]=='U']
T17=3**17
def rm(x,m): return x.numerator*pow(x.denominator,-1,m)%m if m>1 else 0
def label(x,p,q,maxit=4000):
    """follow T on centre x with a=2^p3^q; return class label"""
    for _ in range(maxit):
        if x==-1: return ('T',(p+q)//2)      # phase-0 pairs {2k,2k+1}
        if x==-5: return ('F',2*p+3*q)
        if x==-17: return ('S',7*p+11*q)
        if x==0: return ('Z',0)
        if x==1: return ('P',0)
        if x.numerator%2==0: x/=2; p-=1
        else: x=(3*x+1)/2; p-=1; q+=1
    return ('?',0)
def marked(z,b,N):
    v=z+(N+1)*b
    return [ (m*n,res) for m,n,res in MK if rm(z,m)==res%m and rm(v,n)==res%n ]
SREACH={('T',0),('F',7),('S',28),('S',38),('S',35)}
ZMAX=int(sys.argv[1]) if len(sys.argv)>1 else 3000
BLO,BHI=Q(sys.argv[2]),Q(sys.argv[3])
hits=Counter(); ex={}
bs=[]
for j in range(-15,45):
    for i in range(-101,40):
        b=Q(2)**i*Q(3)**j
        if BLO<=b<BHI: bs.append((i,j,b))
print(len(bs),'b values',file=sys.stderr)
cache={}
for N in U:
    for i,j,b in bs:
        k=max(0,-j); mod=3**(k+2)
        # n/3^k + (N+1)*b = 1 mod 9  <=> n + (N+1)*2^i*3^(j+k) = 3^k mod 3^(k+2)
        base=Q(2)**i*3**(j+k)
        n0=(3**k - (N+1)*rm(base,mod))%mod
        n=n0-mod*((n0+ZMAX*3**k)//mod)
        while n<=3**k:
            z=Q(n,3**k)
            x=9*z-1
            key=(x,i,j)
            if key not in cache: cache[key]=label(x,i,j+2)
            lab=cache[key]
            mk=marked(z,b,N)
            free=not mk
            hits[(lab in SREACH, free)]+=1
            if lab in SREACH:
                ex.setdefault((z,b,lab,tuple(mk)),[]).append(N)
            n+=mod
print(hits)
for (z,b,lab,mk),Ns in sorted(ex.items(),key=lambda t:-len(t[1])):
    print(f'z={z} b={b} ({float(b):.4f}) class={lab} marks={mk} classes={len(Ns)}')
