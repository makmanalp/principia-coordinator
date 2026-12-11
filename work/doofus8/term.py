# terminals of the selected companion-five paths. Doofus8
import json,sys
from fractions import Fraction as F
G=json.load(open('<scratch>/d8graph.json'))
H=G['H'];N=G['N'];C=G['C']
memo={}
def terms(i):
    """set of (c0,c1): terminal value c0+c1*u at node i parameter u"""
    if i in memo: return memo[i]
    n=N[i]; out=set()
    claims=[j for j in n['deps']]  # header defined for all <4865
    for (g,j,back,prior) in n['edges']:
        if prior is None: out.add((g[0],g[1]))
        else:
            d=H[claims[prior]]
            js=[x for x in n['deps'] if H[x]==d]
            off=(g[0]-d[0])//d[1]; st=g[1]//d[1]
            assert d[0]+d[1]*off==g[0] and d[1]*st==g[1]
            for x in js:
                assert x<i
                for (c0,c1) in terms(x): out.add((c0+c1*off,c1*st))
    memo[i]=out; return out
import sys
sys.setrecursionlimit(100000)
tot=0; dens=F(0); rows=[]
for (r,m,idx,p0,p1) in C:
    ts=terms(idx)
    for (c0,c1) in ts:
        a=c0+c1*p0; s=c1*p1
        assert a%576==82 and s%576==0
        rows.append((r,m,idx,a,s))
        dens+=F(576,s)
print('cells',len(C),'distinct nodes used',len(set(c[2] for c in C)),'terminal rays',len(rows))
print('max terminals/node',max(len(v) for v in memo.values()),'nodes reached',len(memo))
print('sum of densities among H1 parents (all H2 callers):',float(dens))
# caller density share: each cell has H2 share 1/m
import collections
# ratio terminal/caller sizes
import math
hist=collections.Counter()
for (r,m,idx,a,s) in rows:
    hist[round(math.log2(s/(2304*m)))]+=F(576,s)
print('log2(c/B) slope ratio -> density:',sorted((k,float(v)) for k,v in hist.items()))
json.dump(rows,open('<scratch>/d8rows.json','w'))
