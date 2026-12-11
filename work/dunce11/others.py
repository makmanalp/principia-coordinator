import json,sys,collections
sys.path.insert(0,"<repo>/work/dunce11"); from loops import *
from math import gcd
KC=json.load(open(S+'d8kc.json'))
def inter(c1,m1,c2,m2):
    g=gcd(m1,m2)
    if (c1-c2)%g: return None
    l=m1//g*m2
    k=((c2-c1)//g*pow(m1//g,-1,m2//g))%(m2//g) if m2//g>1 else 0
    return ((c1+m1*k)%l,l)
for nd in [156,2011,1991,2008,1990,1989,215,2047,2018,2043]:
    cs=[c for c in C if c[2]==nd]
    for (r,m,idx,p0,p1) in cs:
        b0=2098+2304*r; M=2304*m
        f=N[nd]['form']; assert (f[0]+f[1]*p0,f[1]*p1)==(b0,M),(nd,p0,p1)
        g=N[nd]['edges'][0][0]; rel=Fr(g[1],f[1])
        acc=collections.Counter(); tot=Fr(0)
        for c,s in KC['foot']:
            x=inter(b0,M,c,s)
            if not x: continue
            u0=(x[0]-b0)//M; st=x[1]//M
            pat=shortest(states(nd,p0+p1*u0,p1*st)); w=Fr(M,x[1]); tot+=w
            acc['drop1' if 1 not in pat else 'only1' if pat==[1] else 'needs1']+=w
        print(nd,'cell t=%d mod %d'%(r,m),'hop1 ratio',rel,'hops',len(N[nd]['edges']),'foot share of cell %.4f'%float(tot),{k:round(float(x/tot),3) for k,x in acc.items()} if tot else {})
