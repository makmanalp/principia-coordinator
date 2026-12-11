"""Transfer test 1: the grade-ladder mechanism of ThreeGradeLadder/ThreeUniformLadderRank
(kolpakovalexander et al.) at grades below 26.
X_G(n) := P(1+2^G n).  Sources: 303@a: X_{a-1}<->X_{a+1}; 314@a: X_a<->X_{a+4}.
A centre c (first hit of 1 after k steps, o odd; 9c-1: k', o') gives for H>=max(k,k'), E>=0,
helper h = c + 2^H 3^E n :  Q(h)  <->  (X_{H-k+2E+2o}(n) <-> X_{H-k'+2E+4+2o'}(n)),
usable as a Below-helper iff h is a Bottom (224/303/314) with h = 1 mod 9.
Exact integer search + replay."""
import sys, json
from collections import defaultdict
KMAX=int(sys.argv[1]) if len(sys.argv)>1 else 40
OMAX=int(sys.argv[2]) if len(sys.argv)>2 else 99
GMAX=34
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def hit(x,cap=140):
    k=o=0
    while x!=1:
        if k>=cap: return None
        o+=x&1; x=T(x); k+=1
    return k,o
# backward tree from 1 (first-hit times)
level={1:0}; frontier=[(1,0)]; cents=[]
for k in range(1,KMAX+1):
    nf=[]
    for x,o in frontier:
        y=2*x
        if y!=1: nf.append((y,o))
        if (2*x-1)%3==0:
            y=(2*x-1)//3
            if y>1 and y%2==1 and o+1<=OMAX: nf.append((y,o+1))
    frontier=nf
    for c,o in frontier:
        if c%32 in (20,18) or c%16==11: cents.append((c,k,o))
print("centres with Bottom 2-adic residue, k<=%d: %d"%(KMAX,len(cents)))
def row(h):
    if h%288==244: return 224
    if h%144==91: return 303
    if h%288==82: return 314
    return None
def v2(x):
    v=0
    while x%2==0: x//=2; v+=1
    return v
def height(h):
    r=row(h)
    if r==224: return v2((h-20)//4)
    if r==303: return v2(3*h-1)
    if r==314: return v2((9*h-2)//16)
links=defaultdict(dict)   # class r -> (g1,g2) -> best (size exponent, data)
for c,k,o in cents:
    up=hit(9*c-1)
    if up is None: continue
    k2,o2=up
    H0=max(k-1,k2-1,6)
    for E in (0,1,2):
        for H in range(H0,H0+6):
            g1=H-k+2*E+2*o; g2=H-k2+2*E+4+2*o2
            if max(g1,g2)>GMAX: continue
            m=2**H*3**E
            for r in range(9):
                h=c+m*r
                if h%9!=1 or row(h) is None: continue
                if E>=2 and r>0: continue
                rs=range(9) if E>=2 else [r]
                cost=H+E*1.585-min(g1,g2)   # log2(helper/ (2^g n))
                for rr in rs:
                    key=(min(g1,g2),max(g1,g2))
                    old=links[rr].get(key)
                    if old is None or cost<old[0]:
                        links[rr][key]=(cost,c,H,E,k,o,k2,o2,row(h))
# replay check of every kept link on sample n
import random
random.seed(1); bad=0; tot=0
for r in range(9):
    for (a,b),(cost,c,H,E,k,o,k2,o2,rw) in links[r].items():
        for _ in range(3):
            n=9*random.randrange(1,10**6)+r
            if E>=2: n=random.randrange(1,10**7)
            h=c+2**H*3**E*n
            assert h%9==1 and row(h)==rw
            g1=H-k+2*E+2*o; g2=H-k2+2*E+4+2*o2
            def meet(x,kx,y,ky):
                xs=[x]
                for _ in range(kx): xs.append(T(xs[-1]))
                for _ in range(ky+1):
                    if y in xs[-3:]: return True
                    y=T(y)
                return False
            okk=meet(h,k,1+2**g1*n,2*(E+o)) and meet(9*h-1,k2,1+2**g2*n,2*(E+2+o2))
            x=y=x2=y2=0 if okk else 1
            if not okk: x=1;y=2
            tot+=1
            if x!=y or x2!=y2: bad+=1
print("replay: %d link instances, %d failures"%(tot,bad))
# connectivity per class
def comp(r):
    p=list(range(GMAX+1))
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    for (a,b) in links[r]: p[f(a)]=f(b)
    return f
fs=[comp(r) for r in range(9)]
print("links per class:",[len(links[r]) for r in range(9)])
print("min grade touched per class:",[min(a for a,b in links[r]) if links[r] else None for r in range(9)])
print("\n303@a needs X_{a-1}~X_{a+1}; 314@a needs X_a~X_{a+4}. classes (n mod 9) connected:")
for a in range(1,30):
    c303=[r for r in range(9) if a>=2 and fs[r](a-1)==fs[r](a+1)]
    c314=[r for r in range(9) if fs[r](a)==fs[r](a+4)]
    print("a=%2d  303: %-28s 314: %s"%(a,c303 if len(c303)<9 else "ALL",c314 if len(c314)<9 else "ALL"))
json.dump({str(r):{"%d,%d"%k:v for k,v in links[r].items()} for r in range(9)},open("links_k%d_o%d.json"%(KMAX,OMAX),"w"))
# adjacent links G,G+1 available for all classes
print("\nadjacent links X_G<->X_{G+1} present, by class count:")
for G in range(3,30):
    cl=[r for r in range(9) if (G,G+1) in links[r]]
    print(G,len(cl),cl if len(cl)<9 else "ALL", [ (links[r][(G,G+1)][1],links[r][(G,G+1)][2],links[r][(G,G+1)][3],links[r][(G,G+1)][8]) for r in cl[:2]])
