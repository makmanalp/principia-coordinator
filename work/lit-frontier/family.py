# Four affine arms under one Haar root x: a=x, b=3x+2 (helper c), a'=9x-1, b'=9c-1=27x+17.
# Equality partition of (T^t arm) at marks; tests Leen-geometry Cor 4.3 / Thm 6.1 shapes for affine arms.
import random, math, sys
from collections import Counter
N=int(sys.argv[1]); marks=[64,256,1024]; random.seed(2026)
T=lambda v:(v>>1) if v&1==0 else (3*v+1)>>1
cnt={m:Counter() for m in marks}
for _ in range(N):
    x=random.getrandbits(marks[-1]+64)|(1<<(marks[-1]+70))
    arms=[x,3*x+2,9*x-1,27*x+17]; t=0
    for m in marks:
        while t<m:
            arms=[T(v) for v in arms]; t+=1
        vals={}
        lab=tuple(vals.setdefault(v,len(vals)) for v in arms)
        cnt[m][lab]+=1
names={(0,0,0,0):'all merged',(0,0,1,1):'ab|a\'b\' (helper cut)',(0,1,0,1):'aa\'|bb\'',(0,1,1,0):'ab\'|ba\'',
       (0,1,1,1):'a|rest',(0,1,0,0):'b|rest',(0,0,1,0):'a\'|rest',(0,0,0,1):'b\'|rest'}
for m in marks:
    c=cnt[m]; three=sum(v for k,v in c.items() if max(k)>=2)
    unm=sum(v for k,v in c.items() if k[0]!=k[2])
    print('t=%d  P(>=3 classes)=%.4f  sqrt(t)*that=%.2f  P(a!~a\')=%.4f  helper cut share of a!~a\' = %.3f'%(m,three/N,three/N*math.sqrt(m),unm/N,c[(0,0,1,1)]/max(unm,1)))
    print('   ',', '.join('%s %.3f'%(names.get(k,str(k)),v/N) for k,v in sorted(c.items(),key=lambda kv:-kv[1]) if max(k)<2))
