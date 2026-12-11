# Foot subclasses of the five cells. Dunce11
import json,sys,math,collections
from math import gcd
from fractions import Fraction as Fr
S='<scratch>/'
KC=json.load(open(S+'d8kc.json')); G=json.load(open(S+'d8graph.json'))
H=G['H'];N=G['N'];C=G['C']
def v(n,p):
    e=0
    while n and n%p==0: n//=p; e+=1
    return e
def inter(c1,m1,c2,m2):
    g=gcd(m1,m2)
    if (c1-c2)%g: return None
    l=m1//g*m2
    k=((c2-c1)//g*pow(m1//g,-1,m2//g))%(m2//g) if m2//g>1 else 0
    return ((c1+m1*k)%l,l)
NODES=[87,97,1951,1988,2007]
out={}
for nd in NODES:
    (r,m,idx,p0,p1),=[c for c in C if c[2]==nd]
    b0=2098+2304*r; M=2304*m
    subs={}
    for key in ['foot','img','leg','ji','ds','vl','cal']:
        for c,s in KC[key]:
            x=inter(b0,M,c,s)
            if x: subs.setdefault(x,set()).add(key)
    # drop subclasses contained in another
    L=sorted(subs,key=lambda x:x[1])
    keep=[]
    for x in L:
        if any(x[1]%y[1]==0 and x[0]%y[1]==y[0] and subs[y]==subs[x] for y in keep): continue
        keep.append(x)
    tot=sum(Fr(M,x[1]) for x in keep if 'foot' in subs[x])
    print('node',nd,'cell B=%d mod %d (2^%d 3^%d)'%(b0,M,v(M,2),v(M,3)),'subclasses',len(keep),'foot share of cell (sum)',float(tot))
    cnt=collections.Counter()
    for x in keep:
        cnt[(v(x[1],2),v(x[1],3),tuple(sorted(subs[x])))]+=1
    for k,n in sorted(cnt.items()): print('   2^%d 3^%d %s x%d  each share %.3g'%(k[0],k[1],k[2],n,M/(2**k[0]*3**k[1])))
    out[nd]=dict(cell=(b0,M),subs=[(x[0],x[1],sorted(subs[x])) for x in keep])
json.dump(out,open('subs.json','w'))
