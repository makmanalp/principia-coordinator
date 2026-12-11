import sys; sys.path.insert(0,"<scratch>/d10s")
from lib import *
Lj=json.load(open('lists.json'))
FOOT={k.split('|')[1]:f for k,(fn,t,f) in Lj.items() if k.startswith('Row314FootRank|') and t=='Gate'}
print('foot books',len(FOOT), 'gates',sum(len(f) for f in FOOT.values()), 'distinct',len({x for f in FOOT.values() for x in map(tuple,f)}))
Sp=Tower(-366,512,[(2,2)])
hits=[]
for name,forms in FOOT.items():
    for i,(C,S) in enumerate(forms):
        for cl in Sp.meet(C,S): hits.append((cl,name,i,C,S))
for h in hits: print(h, '2^%d 3^%d'%(v(h[4],2),v(h[4],3)))
m,balls=measure([h[0] for h in hits]); print('measure',m, m*3**19, balls)
json.dump(balls,open('balls.json','w'))
# cross-check: helper c=-206+288g in Foot?  (Middle class)
Tw=Tower(-206,288,[(2,2)])
fh=[]
for name,forms in FOOT.items():
    for i,(C,S) in enumerate(forms):
        for cl in Tw.meet(C,S): fh.append((cl,name,i,C,S))
print('Foot on helper tower',fh)
m2,b2=measure([h[0] for h in fh]); print(m2*3**19, 'overlap with balls',inter(b2,balls))
print('max 2-exp in Foot',max(v(S,2) for f in FOOT.values() for C,S in f))
