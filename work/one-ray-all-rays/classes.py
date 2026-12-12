#!/usr/bin/env python3
"""Row membership of the 285 external partners C(t)=a+2^j 3^i t  (reads partners.txt).
For each class: residues of C mod 288 over t; is C ever in row 314 (82 mod 288) or row 224 (244 mod 288)?
Also exact size ratio bounds C(t)/B(t)."""
import sys
from fractions import Fraction as Fr
from collections import Counter
rows=[l.split() for l in open(sys.argv[1]) if not l.startswith('#')]
stat=Counter(); jmin=Counter(); out=[]
for r,d,o,j,a,i in rows:
    r,d,j,a,i=int(r),int(d),int(j),int(a),int(i); s=2**j*3**i
    res=sorted({(a+s*t)%288 for t in range(32)})
    r576=sorted({(a+s*t)%576 for t in range(64)})
    k314=[x for x in res if x==82]; k224=[x for x in res if x==244]
    kind = ('314all' if res==[82] else '314some' if k314 else '') + ('224all' if res==[244] else '224some' if k224 else '')
    kind = kind or 'other'
    B0=82+576*r; Bs=576*3**d
    # ratio C/B: slope ratio and constant ratio
    out.append((r,d,o,j,a,i,kind,res if len(res)<4 else len(res), float(Fr(s,Bs)), float(Fr(a,B0))))
    stat[kind]+=1
for x in out: print(*x)
print('#', sorted(stat.items()))
print('# min slope ratio C/B', min(x[8] for x in out), 'max', max(x[8] for x in out))
print('# min const ratio', min(x[9] for x in out), 'max', max(x[9] for x in out))
print('# a mod 4 odd/even:', Counter((x[4]%2) for x in out), 'j hist', sorted(Counter(x[3] for x in out).items()))
