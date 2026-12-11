"""Hosted-rank measure of one-hop records. For every ExtraCheap-tagged record compute exactly the 2-adic
fraction f of its class on which the helper lies in Called / DirectSupport / VirtualLocalRays (hosted LowDonors);
Interior records have f=1. usage: post2.py in.csv[.gz] [maxE]"""
import sys, json, math, gzip, csv, time
from fractions import Fraction
hd=json.load(open('hosted_donors.json'))
old=json.load(open('../footprints/donors.json'))['ExtraCheap']
pm={}
for S0,C0 in old: pm.setdefault(S0,set()).add(C0)
child={}
for tag in ('Called','DirectSupport','VirtualLocal'):
    for S,C in hd[tag]:
        for S0,cs in pm.items():
            if S%S0==0 and C%S0 in cs:
                child.setdefault((S0,C%S0),{}).setdefault(S,set()).add(C)
print('ExtraCheap gates with hosted sub-gates: %d of %d'%(len(child),len(old)),flush=True)
cache={}
def idx(S0,C0,S,g):
    k=(S0,C0,S,g)
    if k not in cache:
        d={}
        for C in child[(S0,C0)][S]: d.setdefault(C%g,[]).append(C)
        cache[k]=d
    return cache[k]
def frac(H,inc,S0,C0):
    cls=set()
    for S in child.get((S0,C0),()):
        g=math.gcd(inc,S)
        for C in idx(S0,C0,S,g).get(H%g,()):
            per=S//g
            if per&(per-1): continue
            q=((C-H)//g*pow(inc//g,-1,per))%per if per>1 else 0
            cls.add((per,q))
    seen={}; tot=Fraction(0)
    for per,q in sorted(cls):
        if any(q%m in r for m,r in seen.items()): continue
        seen.setdefault(per,set()).add(q); tot+=Fraction(1,per)
    return tot
inp=sys.argv[1]; maxE=int(sys.argv[2]) if len(sys.argv)>2 else 10**9
f=gzip.open(inp,'rt') if inp.endswith('.gz') else open(inp)
recs=[]
for row in csv.DictReader(f):
    recs.append((int(row['period']),int(row['t']),int(row['a']),int(row['H']),int(row['HS']),int(row['gate_mod']),int(row['gate_res']),row['tag']))
recs.sort()
seen={}; seenI={}; lowI=lowE=Fraction(0); upE=Fraction(0); oldm=Fraction(0); tailE=Fraction(0); nE=0; t0=time.time(); fmax=Fraction(0); npos=0
for dt,t,a,H,inc,S0,C0,tag in recs:
    nested=any(t%m in r for m,r in seen.items())
    nestI=any(t%m in r for m,r in seenI.items())
    if tag=='I':
        if not nestI: seenI.setdefault(dt,set()).add(t); lowI+=Fraction(1,dt)
        if not nested: seen.setdefault(dt,set()).add(t); oldm+=Fraction(1,dt)
        continue
    # E record: never blocks others in the hosted count (it is only partly covered)
    if nested: continue   # inside an Interior class already counted, or inside an earlier E class (upper bound keeps the coarser one's f<=1 below)
    nE+=1
    if nE<=maxE:
        fr=frac(H,inc,S0,C0)
        if fr>0: npos+=1
        fmax=max(fmax,fr)
        lowE+=fr/dt; upE+=fr/dt
    else:
        tailE+=Fraction(1,dt)
    # for the old measure and for nesting of E inside E use a separate table
    seen.setdefault(dt,set()).add(t); oldm+=Fraction(1,dt)
print('records',len(recs),'time %.0fs'%(time.time()-t0))
print('old-bundle measure (Interior + all ExtraCheap), disjoint: %.4e'%float(oldm))
print('Interior part: %s = %.4e'%(lowI,float(lowI)))
print('E classes examined',min(nE,maxE),'of',nE,'; with a hosted sub-gate',npos,'; max fraction %.4e'%float(fmax))
print('hosted ExtraCheap part (Called/DirectSupport/VirtualLocal) on examined classes: %.4e ; unexamined tail mass <= %.4e'%(float(lowE),float(tailE)))
print('HOSTED total: >= %.4e (Interior union, exact) ; about %.4e adding the hosted part of the disjoint E classes (+ tail <= %.4e)'%(float(lowI),float(lowI+upE),float(tailE)))
