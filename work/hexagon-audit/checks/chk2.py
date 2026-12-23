import sys
from math import gcd, log2
from fractions import Fraction as Fr
exec(open('chk.py').read().split("print('A: violations")[0])
def two(S):
    best=(0,None)
    for a1 in range(1,S-2):
        for a2 in range(1,S-a1-1):
            K=a1+a2
            if not (K<S<2*K) or 2**S<=3**K: continue
            for b1 in range(1,S-K):
                b2=S-K-b1
                if a1==a2 and b1==b2: continue
                W=[1]*a1+[0]*b1+[1]*a2+[0]*b2
                P,D,k,A=PD(W); g=gcd(P,D); v=log2(g)/A
                if v>best[0]: best=(v,(a1,b1,a2,b2))
    return best
for S in (28,40,48,56,64,72,80,96,112):
    v,w=two(S); print('two-valley S',S,'max log2gcd/S %.3f'%v,w)
# mutated-constant control for 02 Theorem: claim q >= 4*(1-Gam)2^L/(HR) must be rejected
import random; random.seed(1)
while True:
    N=2; Us=[[random.randint(0,1) for _ in range(random.randint(1,6))] for _ in range(N)]
    W=[b for U in Us for b in U]; P,D,k,A=PD(W)
    if k==0 or D<=0 or not primitive(W): continue
    q=D//gcd(P,D); Gam=Fr(3**k,2**A); C=[fixpt(U) for U in Us]
    H=max(max(abs(c.numerator),c.denominator) for c in C); R=sum(abs(C[i]-C[(i+1)%N]) for i in range(N)); L=min(len(U) for U in Us)
    if Fr(q)<4*(1-Gam)*2**L/(H*R): print('control: 4x bound rejected by',Us,'q',q,'4*bound',float(4*(1-Gam)*2**L/(H*R))); break
