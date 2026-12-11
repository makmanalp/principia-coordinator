# Build the descent book: leaves (p,t0) with uniform helper class, explicit clocks; replay on concrete integers.
import sys, math, json, random
from fractions import Fraction
src=open('desc.py').read().split("t_start=")[0].replace("p=int(sys.argv[1]); q=int(sys.argv[2]); cap=float(sys.argv[3]); out=sys.argv[4]","")
exec(src)
random.seed(11)
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def it(x,n):
    for _ in range(n): x=T(x)
    return x
book=[]; covered=[]
def is_cov(p,t0): return any(t0%(1<<pp)==tt for pp,tt in covered)
for p in range(8,19):
    P=1<<p; new=[]
    for t0 in range(P):
        if is_cov(p,t0): continue
        a=2098+2304*t0; b=2304*P
        X=orbit(a,b); Y=orbit(9*a-1,9*b)
        SY={s:j for j,s in enumerate(Y)}; SX={s:i for i,s in enumerate(X)}
        if any(s in SY for s in X): continue      # Merged: already paid, not listed
        cands=[(i,0,ca,cb) for i,(ca,cb) in enumerate(X[1:],1)]
        for j,(ya,yb) in enumerate(Y[1:],1):
            if (ya+1)%9==0 and yb%9==0: cands.append((None,j,(ya+1)//9,yb//9))
        for i,j,ca,cb in cands:
            if not (cb<b or (cb==b and ca<a)) or ca<=0: continue
            c=cls(ca,cb)
            if c in (None,'mixed','paid') or guard_bad(ca,cb): continue
            h0=(ca-82)//288; sb=cb//288; g=math.gcd(sb,32768)
            if h0%g==20871%g: continue
            Zl=orbit(ca,cb); Zu=orbit(9*ca-1,9*cb)
            lo=[(x,SX[s]) for x,s in enumerate(Zl) if s in SX]; hi=[(x,SY[s]) for x,s in enumerate(Zu) if s in SY]
            if lo and hi:
                # clocks: T^iB(B)=T^jc(c) ; T^k(9B-1)=T^l(9c-1)
                new.append(dict(p=p,t0=t0,h0=7+8*t0,hmod=8*P,B0=a,Bs=b,c0=ca,cs=cb,cls=c,iB=lo[0][1],jc=lo[0][0],k=hi[0][1],l=hi[0][0])); break
    covered+= [(p,e['t0']) for e in new]; book+=new
    print(p,len(new),flush=True)
# replay
for e in book:
    for kk in [0,1,2,5,random.getrandbits(40),random.getrandbits(300)]:
        B=e['B0']+e['Bs']*kk; c=e['c0']+e['cs']*kk
        assert B==82+288*(e['h0']+e['hmod']*kk)
        assert 0<c<B and c%288==82
        h=(c-82)//288
        assert (46+162*h)%64 and (56+216*h)%128 and (3*c-278)%4**11
        assert it(B,e['iB'])==it(c,e['jc']) and it(9*B-1,e['k'])==it(9*c-1,e['l'])
share=sum(Fraction(1,1<<e['p']) for e in book)
print('leaves',len(book),'share of comp5 class',share,float(share),'replay ok')
import collections
print(collections.Counter(e['cls'] for e in book))
print('share by cls',{c:float(sum(Fraction(1,1<<e['p']) for e in book if e['cls']==c)) for c in ('o1','o25','o26','o3','o4','o5')})
print('max c/B slope',max(e['cs']/e['Bs'] for e in book))
json.dump(book,open('book.json','w'))
for e in sorted(book,key=lambda e:(e['p'],e['t0']))[:12]:
    print('h=%d+%d*t  a=<%d,%d> c=<%d,%d> %s clocks i=%d j=%d k=%d l=%d'%(e['h0'],e['hmod'],e['B0'],e['Bs'],e['c0'],e['cs'],e['cls'],e['iB'],e['jc'],e['k'],e['l']))
