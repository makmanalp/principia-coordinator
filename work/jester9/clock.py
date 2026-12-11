# clocks of positive seeds: j(a)=least j with T^j(parent a) and T^j(9 parent a -1) both in {1,2}; parent a=82+288a, a even
from fractions import Fraction as Fr
import collections
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def steps(n):
    j=0
    while n>2: n=T(n); j+=1
    return j
N=2*10**6
tot=0.0; hist=collections.Counter(); best=[]
for a in range(0,N,2):
    p=82+288*a; j=max(steps(p),steps(9*p-1)); j=max(j,3)
    # buyer a+2^(j+2)t : share of even h = 2^-(j+1)
    tot+=2.0**-(j+1); hist[j]+=1
    if len(best)<12 or j<best[-1][0]: best=sorted(best+[(j,a)])[:12]
print('even a <',N,'sum 2^-(j+1) =',tot,'min clocks',best)
import math
print('log2 share',math.log2(tot))
