import sys,random,collections
from fractions import Fraction as Fr
sys.path.insert(0,'<repo>/work/footprints')
from lib import *
fn=sys.argv[1]
cells=[tuple(int(x) for x in l.split()) for l in open(fn)]
print('cells',len(cells))
def union(cs):
    S=set(); byD=collections.Counter(); 
    for D,rho in sorted(set(cs)):
        if any((d,rho%3**d) in S for d in range(0,D)): continue
        S.add((D,rho)); byD[D]+=1
    return S,byD
for ci,cap in ((4,'c<B'),(5,'2^30'),(6,'2^65')):
    sel=[(c[0],c[1]) for c in cells if c[ci]]
    S,byD=union(sel); cum=Fr(0)
    raw=collections.Counter(d for d,_ in sel)
    print('== cap',cap,'cells',len(sel),'distinct balls',len(set(sel)),'minimal balls',len(S))
    for D in sorted(byD):
        cum+=Fr(byD[D],3**D)
        print('  D<=%d: cells at D %d, new minimal balls %d, cumulative measure %d/3^%d = %.3e'%(D,raw[D],byD[D],cum*3**D,D,float(cum)))
    # anchors
    for a in (-1,-17,-9,-4,0,-2,-3,-5,-6):
        hitc=[c for c in cells if c[ci] and (a-c[1])%3**c[0]==0]
        print('  anchor h=%d in %d balls'%(a,len(hitc)),hitc[:2])
    # sampled family fraction
    random.seed(7)
    for nm,gen,fam in (('even guarded',lambda:2*random.getrandbits(200),F1),('Kept 7 mod 8',lambda:8*random.getrandbits(200)+7,F2)):
        N=cov=0
        while N<3000:
            h=gen()
            if not fam(h): continue
            N+=1; cov+=any((d,h%3**d) in S for d in set(byD))
        print('  sampled',nm,'members covered',cov,'/',N)
# replay
if len(cells[0])>8:
    random.seed(3); bad=0; N=0
    for c in random.sample(cells,min(400,len(cells))):
        D,rho,n,O,_,c30,c65,GI,c0=c
        for t in (0,1,random.getrandbits(8),random.getrandbits(300)):
            h=rho+3**D*t; B=parent(h)
            num=(1<<n)*243*(h-rho)
            if num%3**O: bad+=1; continue
            cc=c0+num//3**O
            ok=cc>0 and cc%2304==2098 and (hit(XC,cc) or hit(INT,cc)) and ((cc-82)//288)%32768!=20871
            ok=ok and Tk(cc,n)==Tk(B,5) and Tk(9*cc-1,n)==Tk(9*B-1,5)
            if c30: ok=ok and cc<2**30*B
            if c65: ok=ok and cc<2**65*B
            N+=1; bad+=not ok
    print('replay: failures',bad,'of',N)
