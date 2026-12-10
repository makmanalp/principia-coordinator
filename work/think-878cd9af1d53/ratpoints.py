"""Rational-point test for the 214 boundary interface grammar.
World q (q coprime to 6, any sign): integer n stands for the rational n/q.
T(n) = n/2 (n even), (3n+q)/2 (n odd).  Gate: c ~ 9c-q for c = 10q+144p with
v2((27c+2q)/16) in {0,2}  (helper k'=p/q of height 0/2).
Any ray word of the grammar H,O,D,I,G,R valid on a class r mod 2^a3^b is valid at every
rational p/q in that class, so B(k) must be Gamma_q-connected to 9B(k)-1 there.
We compute Gamma_q components (by terminal cycles + gates) and test boundary k=p/q.
"""
import sys
from math import gcd
def v2(n):
    return (n & -n).bit_length()-1
def run(q, PR):
    cyc = {}   # n -> cycle rep (cache)
    def rep(n):
        path=[]; seen={}
        x=n
        while x not in cyc and x not in seen:
            seen[x]=len(path); path.append(x)
            x = x//2 if x%2==0 else (3*x+q)//2
            if len(path)>200000: raise RuntimeError(('long',q,n))
        if x in cyc: r=cyc[x]
        else:
            c=path[seen[x]:]; r=min(c,key=lambda t:(abs(t),t))
        for y in path:
            if abs(y) < 10**7: cyc[y]=r
        return r
    parent={}
    def find(a):
        parent.setdefault(a,a)
        while parent[a]!=a:
            parent[a]=parent[parent[a]]; a=parent[a]
        return a
    def union(a,b):
        a,b=find(a),find(b)
        if a!=b: parent[a]=b
    bnd=[]
    for p in range(-PR,PR+1):
        if gcd(p,abs(q))!=1: continue
        c=10*q+144*p
        fq=(27*c+2*q)
        assert fq%16==0
        fq//=16
        if fq==0: continue
        h=v2(fq)
        a,b=rep(c),rep(9*c-q)
        find(a);find(b)
        if h in (0,2): union(a,b)
        elif h<25: bnd.append((p,h,a,b))
    comps={}
    for a in list(parent): comps.setdefault(find(a),[]).append(a)
    bad=[(p,h,a,b) for (p,h,a,b) in bnd if find(a)!=find(b)]
    return comps,bad,len(bnd)
PR=int(sys.argv[1]) if len(sys.argv)>1 else 3000
QS=[int(s) for s in sys.argv[2].split(',')] if len(sys.argv)>2 else None
if QS is None:
    QS=[s*q for q in range(1,200) if gcd(q,6)==1 for s in (1,-1)]
for q in QS:
    try:
        comps,bad,nb=run(q,PR)
    except RuntimeError as e:
        print(q,'ERR',e); continue
    ncyc=sum(len(v) for v in comps.values())
    print(q,'cycles',ncyc,'components',len(comps),'boundary tested',nb,'separated',len(bad),
          'first',bad[:3] if bad else '', 'comps', sorted(map(sorted,comps.values()))[:6] if len(comps)>1 else '')
    sys.stdout.flush()
