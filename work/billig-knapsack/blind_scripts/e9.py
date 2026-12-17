# E9: which word maximises the cycle minimum s_min = min_rot N/D ?  (rational cycles, D>0)
import math
from itertools import combinations
A=math.log2(3)
def Nof(pos,m): return sum(3**(m-1-i)<<a for i,a in enumerate(pos))
def minrot(pos,k,m):
    best=None
    for i in range(m):
        rot=[(a-pos[i])%k for a in pos[i:]+pos[:i]]
        n=Nof(rot,m)
        if best is None or n<best: best=n
    return best
for (k,m) in [(5,3),(8,5),(13,8),(16,10),(19,11),(21,13),(24,15),(27,17)]:
    D=2**k-3**m
    best=(0,None)
    for rest in combinations(range(1,k),m-1):
        pos=[0]+list(rest)
        # only need words whose own N is the min rotation; cheap filter: compute minrot only if N beats best
        n=Nof(pos,m)
        if n<=best[0]: continue
        if minrot(pos,k,m)==n: best=(n,pos)
    fl=[math.floor(i*k/m) for i in range(m)]
    eps=k/m*math.log(2)-math.log(3)
    pred=sum(2**(-((i*A)%1)) for i in range(m))/m
    print("k=%d m=%d D=%d  max s_min = %.4f at pos=%s ; floor(ik/m) word = %s same=%s ; s_min*3(e^{m eps}-1)/m = %.4f ; (1/m)sum 2^-{i a} = %.4f ; 1/(2ln2)=%.4f"%(
        k,m,D,best[0]/D,best[1],fl,fl==best[1],best[0]/D*3*math.expm1(m*eps)/m,pred,1/(2*math.log(2))))
