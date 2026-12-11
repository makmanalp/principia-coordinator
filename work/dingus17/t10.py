import sys,re; sys.path.insert(0,'<repo>/work/dingus17')
from part import *
from collections import Counter
B=(27023769890578,21134460321792)
def lab(c):
    k=kind(c); return cls314(c) if k=='314' else k
def pay_forms(a,s):
    k=kind(a); c=[]
    for sl,d in IDX[k].items():
        for lf in d.get(a%sl,[]):
            if s%sl==0 and a>=lf['const']: c.append(lf)
    return k,c
from functools import lru_cache
# all variants: returns list of (requests, terminals tuple, nodes)
def variants(a,s,depth=0):
    k,c=pay_forms(a,s); res=[]
    for lf in c:
        u0=(a-lf['const'])//lf['slope']; us=s//lf['slope']
        gl=lf['edges'] if k=='h3' else lf['gates']
        cur=[(0,(),(lf.get('idx'),) if k=='h3' else ())]
        for g in gl:
            ga=g[0]+g[1]*u0; gs=g[1]*us
            if kind(ga)=='314': cur=[(r+1,t+((ga,gs),),n) for r,t,n in cur]
            else:
                sub=variants(ga,gs,depth+1)
                cur=[(r+1+r2,t+t2,n+n2) for r,t,n in cur for r2,t2,n2 in sub]
        res+=cur
    return res
V=variants(*B)
print(len(V))
seen=set()
for r,t,n in sorted(V,key=lambda x:x[0]):
    e=sum(1 for a,s in t if cls314(a)=='E'); key=(r,len(t),e)
    if key in seen: continue
    seen.add(key)
    print('requests',r,'terminals',len(t),'distinct',len(set(t)),'E',e,'distinctE',len({x for x in t if cls314(x[0])=='E'}),'nodes',n)
from fractions import Fraction
from math import log2
tgt=[v for v in V if v[2]==(378, 106, 723, 1013, 51, 646, 530, 414)][0]
T=tgt[1]; print('63 variant: terminals',len(T),'requests incl. 224 intermediates',tgt[0])
t=rd('Row314Ray40Expanded'); i=t.index('def leaves'); j=t.index(']',i)
L39=set((int(a),int(b)) for a,b in re.findall(r'⟨(\d+),(\d+)⟩',t[i:j]))
E=[x for x in T if cls314(x[0])=='E']
print('H1 (82 mod 576) leaves:',len(E))
def sub314(a,s):
    out=set()
    for r,tt,n in variants(a,s):
        out|=set(tt)
    return out
for a,s in sorted(E):
    r=Fraction(s,B[1]); 
    # does the leaf's own (II)+(I) expansion return to the caller form?
    back=B in sub314(a,s)
    print(a,s,'slope ratio',r,'log2 %.2f'%log2(r),'const ratio %.2f'%(a/B[0]),'in39',(a,s) in L39,'h even',((a-82)//288)%2==0,'returns_to_caller',back)
# any terminal (all 63) returning to caller?
print('terminals whose own payment requests the caller again:',[(a,s,cls314(a)) for a,s in set(T) if B in sub314(a,s)])
print('min ratio over all 63',min(Fraction(s,B[1]) for a,s in T))
