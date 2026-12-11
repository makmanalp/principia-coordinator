# D(t) = I(B) - I(9B-1) - 4, I(n)=2*O(n)-sigma(n) (shortcut steps to first hit of 1, O = odd steps). Gate-free cell <=> D=0.
import random,sys,collections
def I(n):
    s=o=0
    while n!=1:
        if n&1: n=(3*n+1)>>1; o+=1
        else: n>>=1
        s+=1
    return 2*o-s
random.seed(14)
N=int(sys.argv[1])
for bits in [int(x) for x in sys.argv[2:]]:
    c=collections.Counter()
    for _ in range(N):
        t=random.getrandbits(bits)|(1<<(bits-1)) if bits>0 else 0
        B=244+576*t
        c[I(B)-I(9*B-1)-4]+=1
    z=c[0]; print('bits',bits,'N',N,'D=0: %d (%.4f)'%(z,z/N),'odd D: %.4f'%(sum(v for k,v in c.items() if k&1)/N),'top:',sorted(c.items(),key=lambda kv:-kv[1])[:9],flush=True)
