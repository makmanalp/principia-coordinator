import sys; sys.path.insert(0,'<repo>/work/dingus17')
from graph import *
from collections import Counter
import math
print('h6 leaves',len(I6),'gate-free',sum(1 for l in I6 if not l['gates']))
bad=Counter(); tgt=Counter()
allL=[('II',l) for l in II+I6]+[('I',l) for l in I4+I5+I7+N]
for side,l in allL:
    src=kind(l['const']); 
    if src=='314': src=cls314(l['const'])
    for g in l['gates']:
        ks=set()
        for u in range(40):
            c=g[0]+g[1]*u; k=kind(c)
            if k=='314':
                cc=cls314(c); ks.add(cc)
                if cc=='guard' or (3*c-278)%(4**11)==0: bad[(side,'314bad')]+=1
            elif k not in('h3','h4','h5','h6','h7'): bad[(side,k)]+=1
            else: ks.add(k)
            _,lv=leaves_of(c)
            if not lv: bad[(side,k,'nopay')]+=1
        for k in ks: tgt[(src,k)]+=1
print('bad',bad)
for k in sorted(tgt): print(k,tgt[k])
