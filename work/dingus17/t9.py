import sys,re; sys.path.insert(0,'<repo>/work/dingus17')
from part import *
from collections import Counter
import itertools
B=(27023769890578,21134460321792)
def lab(c):
    k=kind(c); return cls314(c) if k=='314' else k
def pay_forms(a,s):
    k=kind(a); c=[]
    for sl,d in IDX[k].items():
        for lf in d.get(a%sl,[]):
            if s%sl==0 and a>=lf['const']: c.append(lf)
    return k,c
def expand(a,s,pref,stats):
    k,c=pay_forms(a,s)
    if k=='h3':
        sel=select((a-244)//576)
        p=[x for x in c if x['idx'] in pref]
        lf=p[0] if p else [x for x in c if x['idx']==sel][0]
        stats['h3nodes'].append((lf['idx'],[x['idx'] for x in c]))
    else: lf=c[0]
    u0=(a-lf['const'])//lf['slope']; us=s//lf['slope']
    out=[]
    gl=lf['edges'] if k=='h3' else lf['gates']
    for g in gl:
        ga=g[0]+g[1]*u0; gs=g[1]*us; stats['req']+=1
        if kind(ga)=='314': out.append((ga,gs))
        else: out+=expand(ga,gs,pref,stats)
    return out
for pref in [(),(378,),(646,),(13,),(368,),(378,368),(646,368),(13,368),(106,378),(106,646)]:
    st={'req':0,'h3nodes':[]}
    T=expand(B[0],B[1],set(pref),st)
    print(pref,'requests',st['req'],'terminals',len(T),'distinct',len(set(T)),dict(Counter(lab(a) for a,s in T)),'nodes',[x[0] for x in st['h3nodes']])
