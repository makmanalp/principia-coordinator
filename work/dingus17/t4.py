import sys; sys.path.insert(0,'<repo>/work/dingus17')
from graph import *
G0=[(1018,1024),(1274,2048),(2810,4096)]
def g0(c):
    t=(c-2836)//4608
    return any(t%m==r for r,m in G0)
l=[l for l in II if l['const']==387442 and l['slope']==589824][0]
hits=[k for k in range(4096*4) if all(g0(g[0]+g[1]*k) for g in l['gates'])]
print('J3 leaf k with all gates gate-free:',hits[:5],len(hits))
print('per gate',[sum(g0(g[0]+g[1]*k) for k in range(4096)) for g in l['gates']])
l=[l for l in II if l['const']==28882 and l['slope']==36864][0]
print('E leaf',sum(g0(l['gates'][0][0]+l['gates'][0][1]*k) for k in range(4096)))
# disjointness of classes within each book
from collections import defaultdict
import math
books=defaultdict(list)
for x in II+I6+I4+I5+I7: books[x['book']].append(x)
for b,L in books.items():
    ov=0
    for i in range(len(L)):
        for j in range(i):
            a,b2=L[i],L[j]; g=math.gcd(a['slope'],b2['slope'])
            if (a['const']-b2['const'])%g==0: ov+=1
    print(b,len(L),'overlapping pairs',ov)
# check gate-free h6 leaves: verify directly orbits? just print
