import sys,re; sys.path.insert(0,'<repo>/work/dingus17')
from part import *
from math import log2, gcd
from collections import Counter
t=rd('Row314Ray40Expanded'); i=t.index('def leaves'); j=t.index(']',i)
L39=[(int(a),int(b)) for a,b in re.findall(r'⟨(\d+),(\d+)⟩',t[i:j])]
B=(27023769890578,21134460321792)
def lab(c):
    k=kind(c); return cls314(c) if k=='314' else k
print('39 leaves classes',Counter(lab(a) if (b%9216==0) else 'mixed' for a,b in L39), 'distinct',len(set(L39)))
# our leaf for caller
k,lv=leaves_of(B[0]); l,u=lv[0]
print('caller leaf',l['book'],l['const'],l['slope'],'u0',u,'B slope/leaf slope',B[1]/l['slope'], 'leaf index in book',[x for x in II if x['book']==l['book']].index(l))
# symbolic expansion: form (a,s) in t. For affine family c(t)=a+s t find payment node for all t (require single leaf): 
def pay_forms(a,s,alt=None):
    k=kind(a)
    cands=[]
    for sl,d in IDX[k].items():
        for lf in d.get(a%sl,[]):
            if s%sl==0 and a>=lf['const']: cands.append(lf)
    return k,cands
def expand(a,s,choose,depth=0,trace=None):
    """return list of terminal 314 forms; 224 forms expanded via (I)."""
    k,c=pay_forms(a,s)
    if k=='h3':
        t0=(a-244)//576
        sel=select(t0)
        c2=[x for x in c if x['idx']==sel] or c
        # check selection is uniform in t? use choose hook
        lf=choose(a,s,c,c2)
    else:
        assert len(c)==1,(a,s,k,len(c)); lf=c[0]
    u0=(a-lf['const'])//lf['slope']; us=s//lf['slope']
    out=[]
    gl=lf['edges'] if k=='h3' else [g+(None,) for g in lf['gates']]
    for g in gl:
        ga=g[0]+g[1]*u0; gs=g[1]*us
        if kind(ga)=='314': out.append((ga,gs))
        else: out+=expand(ga,gs,choose,depth+1)
    return out
k,c=pay_forms(*B); lf=c[0]; u0=(B[0]-lf['const'])//lf['slope']; us=B[1]//lf['slope']
tops=[(g[0]+g[1]*u0,g[1]*us) for g in lf['gates']]
print('top gates',[(x,lab(x[0])) for x in tops])
for name,choose in [('selected',lambda a,s,c,c2:c2[0]),('alt378',lambda a,s,c,c2:([x for x in c if x['idx']==378] or c2)[0])]:
    T=[]
    for ga,gs in tops:
        if kind(ga)=='314': T.append((ga,gs))
        else:
            k2,c2=pay_forms(ga,gs)
            print(name,' gate',ga,lab(ga),'h3 cands',[x['idx'] for x in c2] if k2=='h3' else k2)
            T+=expand(ga,gs,choose)
    print(name,'terminals',len(T),'distinct',len(set(T)),Counter(lab(a) for a,s in T),'match39',set(T)==set(L39))
    if name=='selected': TS=T
import json; json.dump(TS,open('ray40_sel.json','w'))
