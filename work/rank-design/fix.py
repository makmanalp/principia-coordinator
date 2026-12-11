import json
from collections import Counter,defaultdict
certs=json.load(open('certs.json')); edges=json.load(open('edges.json'))
n=len(certs)
S=set(range(n))
def cont(g,S):
    # every residue class of u lands only in certs of S (all alternatives)
    for ys,v in g['targets']:
        if isinstance(ys[0],str) or not all(y in S for y in ys): return False
    return True
ch=True
while ch:
    ch=False
    for i in list(S):
        if not any(cont(g,S) for g in edges[i]):
            S.discard(i); ch=True
print('greatest fixed point S: ',Counter(certs[i]['kind'] for i in S), 'of', Counter(c['kind'] for c in certs))
print('314 certs in S:',[certs[i]['name'] for i in S if certs[i]['kind']=='314'])
# least fixed point T: certs all of whose gates land only in T / closed (terminating) ; uncovered counted separately
T=set(); ch=True
while ch:
    ch=False
    for i in range(n):
        if i in T: continue
        if all(all((isinstance(ys[0],str) and ys[0].startswith('closed')) or (not isinstance(ys[0],str) and all(y in T for y in ys)) for ys,v in g['targets']) for g in edges[i]):
            T.add(i); ch=True
print('terminating T:',Counter(certs[i]['kind'] for i in T))
# explicit total cycle: edges X->Y where gate has single target class and single cert
tot=defaultdict(list)
for i in S:
    for g in edges[i]:
        if len(g['targets'])==1 and len(g['targets'][0][0])==1 and not isinstance(g['targets'][0][0][0],str):
            y=g['targets'][0][0][0]
            if y in S: tot[i].append((y,g))
# BFS shortest cycle through each 314 cert
from collections import deque
best=None
for s in [i for i in S if certs[i]['kind']=='314']:
    q=deque([(s,[])]); seen={s}
    while q:
        x,path=q.popleft()
        for y,g in tot[x]:
            if y==s:
                cyc=path+[(x,g,y)]
                if best is None or len(cyc)<len(best): best=cyc
                q.clear(); break
            if y not in seen and len(path)<8:
                seen.add(y); q.append((y,path+[(x,g,y)]))
    print('shortest total cycle through',certs[s]['name'],':', 'none' if not q and best is None else '')
if best:
    from fractions import Fraction as F
    prod=F(1)
    for x,g,y in best:
        X=certs[x]; Y=certs[y]
        # index map: helper = c0+K u = aY + sY u'  => u' = (c0-aY)/sY + (K/sY) u
        r=F(g['K'],X['s']); prod*=r
        print('%s  b=%d+%d u  --gate c=%d+%d u (slope ratio %s ~ %.4g; const ratio %.4g)-->  %s  (index u\'=%d+%d u)'%(X['name'],X['a'],X['s'],g['c0'],g['K'],r,float(r),g['c0']/X['a'],Y['name'],(g['c0']-Y['a'])//Y['s'],g['K']//Y['s']))
    print('slope-ratio product around cycle:',prod,float(prod))
json.dump(sorted(S),open('S.json','w'))
