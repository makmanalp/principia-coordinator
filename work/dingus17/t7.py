import sys; sys.path.insert(0,'<repo>/work/dingus17')
from part import *
from math import log2
from collections import Counter
import statistics
def lab(c):
    k=kind(c); return cls314(c) if k=='314' else k
def stats(name,L,prim_only=False):
    r=[];tg=Counter();n314=0;free=0
    for l in L:
        gs=l['gates'] if not prim_only else [e[:4] for e in l['edges'] if e[4] is None]
        has=False
        for g in gs:
            lo=min(g[0]/l['const'],g[1]/l['slope']); hi=max(g[0]/l['const'],g[1]/l['slope'])
            r.append((log2(lo),log2(hi)))
            ks={lab(g[0]+g[1]*u) for u in range(30)}
            for k in ks: tg[k]+=1
            if any(not k.startswith('h') for k in ks): has=True
        if not has: free+=1
    print(name,'leaves',len(L),'gates',len(r),'log2(c/b) min %.1f med %.1f max %.1f'%(min(x[0] for x in r),statistics.median(x[1] for x in r),max(x[1] for x in r)),'c<b gates',sum(1 for x in r if x[1]<0),'leaves w/o 314 gate',free,dict(sorted(tg.items())))
stats('h3 primitive',N,True); stats('h4',I4); stats('h5',I5); stats('h7',I7); stats('h6own',I6)
for nm in ['EEven','EOdd','Ball','J2','J3','I2','I3','J4']:
    stats(nm,[l for l in II if l['book'].endswith(nm)])
# h3 fee distribution
fees=sorted(n['fee'].bit_length() for n in N); print('h3 fee bits min/med/max',fees[0],fees[len(fees)//2],fees[-1])
# h4 leaves without 314 gate: list t classes
f4=[l for l in I4 if all(kind(g[0]+g[1]*u)=='h3' for g in l['gates'] for u in range(30))]
print('h4 314-free leaves (t mod period):',[((l['const']-1108)//1152,l['slope']//1152) for l in f4])
from fractions import Fraction
print('share of h4:',sum(Fraction(1152,l['slope']) for l in f4))
f5=[l for l in I5 if all(kind(g[0]+g[1]*u) in('h3','h4') for g in l['gates'] for u in range(30))]
print('h5 leaves w/o 314 gate',[((l['const']-1684)//2304,l['slope']//2304,[lab(g[0]) for g in l['gates']]) for l in f5])
f7=[l for l in I7 if all(kind(g[0]+g[1]*u).startswith('h') for g in l['gates'] for u in range(30))]
print('h7 leaves w/o 314 gate',[((l['const']-532)//9216,l['slope']//9216,[lab(g[0]) for g in l['gates']]) for l in f7])
