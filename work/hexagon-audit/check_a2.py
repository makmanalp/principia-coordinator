"""Independent replay of draft A section 5 tests, from the stated inequalities (not their code)."""
import math
kept=[]
for K in range(1,4097):
    s=(3**K).bit_length(); D0=2**s-3**K
    # test 1: 2^floor(K/3) D0^4 <= (2K)^6 2^(4s)
    if 2**(K//3)*D0**4 <= (2*K)**6*2**(4*s):
        kept.append((K*2**s//(3*D0),K,s))
print(len(kept), max(kept), max(k for _,k,_ in kept))
bound=max(kept)[0]
odd=0; bad=[]
for x0 in range(1,bound+1,2):
    odd+=1; x=x0; t=0
    while x!=1 and t<10000:
        x = x//2 if x%2==0 else (3*x+1)//2; t+=1
    if x!=1: bad.append(x0)
print('odd starts',odd,'failures',bad[:3])
# Lemma cutoff: smallest S0 such that S/10 < 31 log2 S + 22 fails for all S>=S0 (scan)
last=max(S for S in range(2,100000) if S/10 < 31*math.log2(S)+22)
print('largest S with S/10<31log2S+22:', last)
# 11101100 example: counts and periodic point
w='11101100'
def gaps(w,A):
    n=len(w); idx=[i for i,c in enumerate(w) if c==A]
    return sorted({(idx[(j+1)%len(idx)]-i-1)%n for j,i in enumerate(idx)})
print('11101100 gaps at 1:',gaps(w,'1'),' at 0:',gaps(w,'0'))
from fractions import Fraction as Fr
k=0;c=0;s=0
for b in w:
    if b=='1': c=3*c+2**s; k+=1
    s+=1
print(' periodic point', Fr(c, 2**s-3**k))
