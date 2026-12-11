import json,sys
from math import gcd
from collections import Counter,defaultdict
exec(open('build.py').read().split("# sanity")[0].split("sa=json.load")[0].split("certs=[]")[0])  # helpers only (rd, regexes)
certs=json.load(open('certs.json'))
def v2(x):
    n=0
    while x%2==0: x//=2;n+=1
    return n
def kind(c):
    if c%288==244:
        h=v2(56+72*(c//288)); return '224h%d'%h if h<8 else '224closed'
    if c%144==91:
        h=v2(3*c-1); return '303h%d'%h if h<7 else '303closed'
    if c%288==82:
        h=c//288
        if v2(46+162*h)>=6 or v2(56+216*h)>=7: return '314closed'
        return '314'
    return 'other'
bykind=defaultdict(list)
for i,c in enumerate(certs): bykind[c['kind']].append(i)
def inY(val,Y):
    c=certs[Y]
    if val<c['a'] or (val-c['a'])%c['s']: return False
    if c.get('excl') and val%c['excl'][1]==c['excl'][0]: return False
    return True
# per gate: map residue classes of u -> set of certs (or 'closed'/'unknown')
edges=[]  # per cert: list of gates: dict(c0,K,M,targets: list over u mod M of tuple(certs) , kinds)
CAP=20000
big=0
for i,X in enumerate(certs):
    gl=[]
    for (c0,K) in X['gates']:
        ks={kind(c0+K*u) for u in range(64)}
        cand=[Y for k in ks for Y in bykind.get(k,[]) if (c0-certs[Y]['a'])%gcd(K,certs[Y]['s'])==0]
        M=1
        for Y in cand:
            m=certs[Y]['s']//gcd(K,certs[Y]['s']); M=M*m//gcd(M,m)
            if certs[Y].get('excl'): m=certs[Y]['excl'][1]//gcd(K,certs[Y]['excl'][1]); M=M*m//gcd(M,m)
        exact = M<=CAP
        if not exact: big+=1
        us=range(M) if exact else range(CAP)
        tg=Counter()
        for u in us:
            val=c0+K*u
            k=kind(val)
            ys=tuple(Y for Y in cand if inY(val+K*M*3 if exact else val,Y)) # shift to avoid small-u boundary
            if not ys: ys=('closed:'+k,) if k.endswith('closed') or k=='other' else ('uncovered:'+k,)
            tg[ys]+=1
        gl.append(dict(c0=c0,K=K,kinds=sorted(ks),M=M,exact=exact,targets=[(list(k),v) for k,v in tg.items()],ratio=max(c0/X['a'],K/X['s'])))
    edges.append(gl)
print('gates with sampled (inexact) residue enumeration:',big)
json.dump(edges,open('edges.json','w'))
# summary of kinds edges
ke=defaultdict(lambda:[0,0.0])
for i,X in enumerate(certs):
    for g in edges[i]:
        for k in g['kinds']:
            e=ke[(X['kind'],k)]; e[0]+=1; e[1]=max(e[1],g['ratio'])
for k in sorted(ke): print('%-7s -> %-10s gates=%4d  max ratio=%.4g'%(k[0],k[1],ke[k][0],ke[k][1]))
unc=Counter()
for i,X in enumerate(certs):
    for g in edges[i]:
        for ys,v in g['targets']:
            if isinstance(ys[0],str): unc[(X['kind'],ys[0])]+=1
print('non-cert targets:',dict(unc))
