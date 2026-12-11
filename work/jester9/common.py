import sys,os,functools,pickle
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/../dunce7')
from model import *
import model as _m
HERE=os.path.dirname(os.path.abspath(__file__))
def v(n,p):
    k=0
    while n%p==0: n//=p;k+=1
    return k
PURE=sorted({(g[0]%g[1],g[1]) for (g,n,i) in FOOTG if g[0]%576==82 and g[1]%576==0 and g[1]==2**v(g[1],2)*9})
B1=2**60          # all ray constants are < 2^57
BIG=6**300        # top-level shift: results hold for parameter >= BIG
def shifted(fn,c,s,*a,by=BIG):
    S=fn(c+s*by,s,*a)
    return reduce_([(M,(r+by)%M) for (M,r) in S])
# cheapsix on each book form, as classes of the book parameter t (valid for t>=B1)
_csf=HERE+'/cs.pkl'
if os.path.exists(_csf): CS=pickle.load(open(_csf,'rb'))
else:
    CS=[sorted(shifted(_m.cheapsix,fc,fs,by=B1)) for (n,fc,fs,ns,l) in BOOK]
    pickle.dump(CS,open(_csf,'wb'))
IDX=[]
for cs in CS:
    d={}
    for (N,rho) in cs:
        a=v(N,2); d.setdefault(a,{}).setdefault(rho%(1<<a),[]).append((N,rho))
    IDX.append(d)
@functools.lru_cache(maxsize=None)
def fast_cheapedge(x0,xs):
    out=[]
    for bi,(n,fc,fs,ns,l) in enumerate(BOOK):
        idx=IDX[bi]
        if not idx: continue
        for g in booklist(ns,l):
            o=onray(x0,xs,g[0],g[1])
            if not o: continue
            (M,r),t0,ts=o
            assert t0>=B1
            e=v(ts,2)
            for a,d in idx.items():
                if a<=e: cand=d.get(t0%(1<<a),())
                else: cand=[c for k,lst in d.items() if (k-t0)%(1<<e)==0 for c in lst]
                for (N,rho) in cand:
                    c=solve(t0,ts,rho,N)
                    if c: out.append((M*c[0],r+M*c[1]))
    return reduce_(out)
_m.cheapedge=fast_cheapedge
def sh(c,s,d=3): return shifted(shield,c,s,d)
def reb(c,s,d=3): return shifted(rebooked,c,s,d)
