# Text-only model of Row314CarrySixShield.Shield CheapSix from the hosted ledger files (lean/).
import re,glob,sys,os
from math import gcd
from fractions import Fraction as Fr
from functools import lru_cache
L=os.path.dirname(os.path.abspath(__file__))+'/lean/'
GATE=re.compile(r'⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩')
def lists(pat,kind):
    out={}
    for fn in sorted(glob.glob(L+pat)):
        for line in open(fn,encoding='utf8'):
            m=re.match(r'def (\w+) : List (?:[\w.]*)'+kind+r' := \[',line)
            if m:
                assert m.group(1) not in out,(m.group(1),fn)
                out[m.group(1)]=[(int(c),int(s),int(k),b=='true') for c,s,k,b in GATE.findall(line)]
    return out
FOOTL=lists('Row314FootData*.lean','Gate')
WIDEL=lists('Row314WideSixData.lean','Gate')
INTL=lists('Row314InteriorBooks*.lean','Receipt')
TICK={}
for p in ('Row314JointOwnOneData*.lean','Row314IndependentOwnOneData*.lean'):
    d=lists(p,'Ticket'); assert not set(d)&set(TICK); TICK.update(d)
def src(fn): return open(L+fn,encoding='utf8').read()
COMP=re.findall(r'\| \w+ : CompanionBook (\w+)',src('Row314FootData.lean'))
CHOSEN=re.findall(r'\| \w+ : Chosen (\w+)',src('Row314WideSixData.lean'))
BOOK=[(n,int(c),int(s),ns,l) for n,c,s,ns,l in re.findall(r'\| (\w+) : Book ⟨(\d+),(\d+)⟩ Row314(FootRank|WideSix)\.(\w+)',src('Row314CarrySixCatalog.lean'))]
REG=[(n,int(c),int(s),l) for n,c,s,l in re.findall(r'\| (\w+) : Registered ⟨(\d+),(\d+)⟩ Row314JointInterior\.(\w+)',src('Row314ConditionalInteriorCore.lean'))]
USED=re.findall(r'\| \w+ : Used (\w+)',src('Row314TwoFamilyIndependentOneBooks.lean'))
DIRECT=[(int(c),int(s)) for c,s in re.findall(r'DirectImages \((\d+)\+(\d+)\*t\)',src('Row314RepriceLower.lean'))]
SIXIM=[(int(c),int(s)) for c,s in re.findall(r'SixImages \((\d+)\+(\d+)\*t\)',src('Row314TwoFamilyLower.lean'))]
assert all(n in FOOTL for n in COMP) and all(n in WIDEL for n in CHOSEN) and all(n in INTL for n in [r[3] for r in REG]) and all(n in TICK for n in USED)
seeds28=[g[0] for g in FOOTL['b81_28']]
FOOTG=[(g,n,i) for n in COMP for i,g in enumerate(FOOTL[n])]
LEGG=[(g,n,i) for n in COMP if [g[0] for g in FOOTL[n]]!=seeds28 for i,g in enumerate(FOOTL[n])]
def booklist(ns,l): return FOOTL[l] if ns=='FootRank' else WIDEL[l]
# ---- classes of the parameter u: (M,r)
ALL=(1,0)
def solve(x0,xs,G,S):
    g=gcd(xs,S)
    if (G-x0)%g: return None
    M=S//g; r=((G-x0)//g*pow(xs//g,-1,M))%M if M>1 else 0
    return (M,r)
def meet(a,b):
    g=gcd(a[0],b[0])
    if (a[1]-b[1])%g: return None
    M=a[0]//g*b[0]
    # crt
    m1,r1=a; m2,r2=b
    k=((r2-r1)//g*pow(m1//g,-1,m2//g))%(m2//g) if m2//g>1 else 0
    return (M,(r1+m1*k)%M)
def divs(M):
    a=0
    while M%2==0: M//=2;a+=1
    b=0
    while M%3==0: M//=3;b+=1
    assert M==1
    return [2**i*3**j for i in range(a+1) for j in range(b+1)]
def reduce_(cl):
    keep=set()
    for c in sorted(set(cl)):
        if not any((d,c[1]%d) in keep for d in divs(c[0])): keep.add(c)
    return frozenset(keep)
def inter(A,B):
    if len(A)>len(B): A,B=B,A
    if len(A)*len(B)<20000: return reduce_([m for a in A for b in B for m in [meet(a,b)] if m])
    byN={}
    for b in B: byN.setdefault(b[0],[]).append(b)
    idx={}
    out=[]
    for a in A:
        for N,bl in byN.items():
            g=gcd(a[0],N); key=(N,g)
            if key not in idx:
                d={}
                for b in bl: d.setdefault(b[1]%g,[]).append(b)
                idx[key]=d
            for b in idx[key].get(a[1]%g,()):
                m=meet(a,b)
                if m: out.append(m)
    return reduce_(out)
def union(*S): return reduce_([c for s in S for c in s])
def within(A,c): return reduce_([m for a in A for m in [meet(a,c)] if m])
@lru_cache(maxsize=None)
def dens(cl):
    if not cl: return Fr(0)
    if ALL in cl: return Fr(1)
    p=2 if any(c[0]%2==0 for c in cl) else 3
    assert all(c[0]%p==0 or c[0]==1 or True for c in cl)
    tot=Fr(0)
    for d in range(p):
        sub=[]
        for (M,r) in cl:
            if M%p==0:
                if r%p==d: sub.append((M//p,(r-d)//p))
            else:
                # u=d+p*v ; need d+p v = r mod M
                sub.append((M,((r-d)*pow(p,-1,M))%M if M>1 else 0))
        tot+=dens(reduce_(sub))
    return tot/p
def full(cl): return dens(cl)==1
LOWFAIL=[]
def onray(x0,xs,G,S):
    """u-class and the t-progression (t0,ts) in w, where u=r+M*w and x0+xs*u=G+S*(t0+ts*w)."""
    c=solve(x0,xs,G,S)
    if c is None: return None
    M,r=c; t0=(x0+xs*r-G)//S; ts=xs*M//S
    if t0<0:
        LOWFAIL.append((x0,xs,G,S,t0)); return None   # conservative: drop
    return c,t0,ts
def lift(c,sub):  # sub classes of w, u=r+M w
    M,r=c
    return [(M*N,r+M*rho) for (N,rho) in sub]
def congr(x0,xs,gates):
    return reduce_([c for (g,_,_) in gates for c in [solve(x0,xs,g[0],g[1])] if c])
def rays(x0,xs,rl):
    return reduce_([o[0] for (G,S) in rl for o in [onray(x0,xs,G,S)] if o])
def mod(x0,xs,m,v):
    c=solve(x0,xs,v,m); return frozenset([c]) if c else frozenset()
@lru_cache(maxsize=None)
def foot(x0,xs): return congr(x0,xs,FOOTG)
@lru_cache(maxsize=None)
def direct(x0,xs): return rays(x0,xs,DIRECT)
@lru_cache(maxsize=None)
def legacy(x0,xs): return inter(mod(x0,xs,576,82),congr(x0,xs,LEGG))
@lru_cache(maxsize=None)
def needed(x0,xs):
    rl=[(g[0],g[1]) for n in CHOSEN for g in WIDEL[n]]
    return inter(inter(mod(x0,xs,576,82),foot(x0,xs)),rays(x0,xs,rl))
def trans(fn,x0,xs,depth):
    if depth<=0: return frozenset()
    one=mod(x0,xs,576,82)
    if not one: return one
    out=[]
    for (n,fc,fs,l) in REG:
        for g in INTL[l]:
            o=onray(x0,xs,g[0],g[1])
            if not o: continue
            c,t0,ts=o
            out+=lift(c,fn(fc+fs*t0,fs*ts,depth-1))
    return inter(one,reduce_(out))
@lru_cache(maxsize=None)
def rebooked(x0,xs,depth):
    return union(legacy(x0,xs),needed(x0,xs),direct(x0,xs),trans(rebooked,x0,xs,depth))
@lru_cache(maxsize=None)
def edge_target(x0,xs):  # exists a, Edge a x
    return rays(x0,xs,[(g[0],g[1]) for (n,c,s,ns,l) in BOOK for g in booklist(ns,l)])
@lru_cache(maxsize=None)
def cheapsix(x0,xs):
    six=mod(x0,xs,4608,946)
    don=rays(x0,xs,[(g[0],g[1]) for n in USED for g in TICK[n]])
    return inter(six,union(don,edge_target(x0,xs),rays(x0,xs,SIXIM)))
@lru_cache(maxsize=None)
def cheapedge(x0,xs):
    out=[]
    for (n,fc,fs,ns,l) in BOOK:
        for g in booklist(ns,l):
            o=onray(x0,xs,g[0],g[1])
            if not o: continue
            c,t0,ts=o
            out+=lift(c,cheapsix(fc+fs*t0,fs*ts))
    return reduce_(out)
@lru_cache(maxsize=None)
def shield(x0,xs,depth):
    s=inter(rebooked(x0,xs,depth),union(direct(x0,xs),cheapedge(x0,xs)))
    return union(s,trans(shield,x0,xs,depth))
if __name__=='__main__':
    print('comp lists',len(COMP),'foot gates',len(FOOTG),'legacy gates',len(LEGG),'chosen',len(CHOSEN),'book',len(BOOK),'registered',len(REG),'used',len(USED),'direct',len(DIRECT),'siximages',len(SIXIM))
    import collections
    print('book list ns',collections.Counter(b[3] for b in BOOK))
