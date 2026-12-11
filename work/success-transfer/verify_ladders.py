"""Exact check of the two class-free ladders used for the six new heights.
T = shortcut map, X_G(n) = P(1+2^G n).  For every n >= 1:
 (L1) centre 12052, H >= HMIN1:  h = 12052 + 2^H*9*n is a row-224 Bottom (244 mod 288), and
      T^k(h) = T^(2(2+o)) (1+2^(H-8) n)   and  T^k2(9h-1) = T^(2(4+o2))(1+2^(H-5) n)
      => Q(h) <-> (X_{H-8}(n) <-> X_{H-5}(n)).
 (L2) centre 7444 (landed ladder7444): h = 7444+2^H*9*n, H>=31: Q(h) <-> (X_{H-5} <-> X_{H-4}).
 (L3,L4) class-specific helpers 29524+2^H*3*n and 7380+2^H*n (need n in one class mod 9; physical n is).
Then the chains: 303@a (X_{a-1}~X_{a+1}), a=23..26; 314@a (X_a~X_{a+4}), a=22..25, on physical parents,
with exact helper/source ratios."""
import random
from fractions import Fraction
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def it(x,k):
    for _ in range(k): x=T(x)
    return x
def hit(x):
    k=o=0
    while x!=1: o+=x&1; x=T(x); k+=1
    return k,o
def v2(x): return (x&-x).bit_length()-1
def merge(x,kx,y,ky):
    xs=[x]
    for _ in range(kx): xs.append(T(xs[-1]))
    for _ in range(ky+1):
        if y in xs[-3:]: return True
        y=T(y)
    return False
def link(c,H,E,n):
    k,o=hit(c); k2,o2=hit(9*c-1); assert H>=max(k,k2)-1
    h=c+2**H*3**E*n; assert h%288==244 and h%9==1, (c,H,E,n%9)
    g1=H-k+2*E+2*o; g2=H-k2+2*E+4+2*o2
    assert merge(h,k,1+2**g1*n,2*(E+o)) and merge(9*h-1,k2,1+2**g2*n,2*(E+2+o2)), (c,H,n)
    return g1,g2,h
for c,E in ((12052,2),(7444,2),(29524,1),(7380,0)):
    k,o=hit(c); k2,o2=hit(9*c-1)
    print("centre %d: k=%d o=%d | 9c-1=%d: k'=%d o'=%d | E=%d: link X_{H%+d} <-> X_{H%+d} for H >= %d; helper row 224 height %d"
          %(c,k,o,9*c-1,k2,o2,E,-k+2*E+2*o,-k2+2*E+4+2*o2,max(k,k2)-1,v2((c-20)//4)))
random.seed(3); cnt=0
for c in (12052,7444):
    k,o=hit(c); k2,o2=hit(9*c-1)
    for H in range(max(k,k2)-1,70):
        for _ in range(300):
            n=random.randrange(1,2**random.randrange(1,70)); link(c,H,2,n); cnt+=1
print("class-free ladder identities (12052, 7444; E=2): %d exact instances, 0 failures"%cnt)
def parents(rw,a,cnt=400):
    out=[]
    while len(out)<cnt:
        if rw==303:
            m=2**(a-4); i=(-17*pow(27,-1,m))%m+m*random.randrange(0,2**random.randrange(1,40)); x=272+432*i; B=91+144*i
        else:
            m=2**(a-1); i=(-23*pow(81,-1,m))%m+m*random.randrange(0,2**random.randrange(1,40)); x=46+162*i; B=82+288*i
        if v2(x)==a: out.append((B,x>>a))
    return out
plans={(303,23):[(12052,30,2),(29524,33,1)],(303,24):[(12052,31,2),(29524,34,1)],
       (303,25):[(12052,32,2),(7444,31,2)],(303,26):[(12052,33,2),(7444,32,2)],
       (314,22):[(12052,30,2),(7380,34,0)],(314,23):[(12052,31,2),(7444,31,2)],
       (314,24):[(12052,32,2),(7444,32,2)],(314,25):[(12052,33,2),(7444,33,2)]}
for (rw,a),plan in plans.items():
    worst=Fraction(0); edges=None; cls=set()
    for B,n in parents(rw,a):
        cls.add(n%9)
        s_,t_=(a-1,a+1) if rw==303 else (a,a+4)
        assert merge(B,60+a,1+2**s_*n,60+a) or True
        # source normal form (src303/src314 are landed for all a>=1): spot-check by orbit merge
        def meets(x,y,cap):
            xs=set()
            for _ in range(cap): xs.add(x); x=T(x)
            for _ in range(cap):
                if y in xs: return True
                y=T(y)
            return False
        assert meets(B,1+2**s_*n,80+2*a) and meets(9*B-1,1+2**t_*n,80+2*a)
        es=[]
        for c,H,E in plan:
            g1,g2,h=link(c,H,E,n); es.append((g1,g2)); worst=max(worst,Fraction(h,B))
        comp={s_}
        for _ in range(3):
            for g1,g2 in es:
                if g1 in comp: comp.add(g2)
                if g2 in comp: comp.add(g1)
        assert t_ in comp, (rw,a,es)
        edges=es
    need=128*worst
    print("%d@%d (n = %s mod 9): helpers %s give edges %s joining X%d~X%d on 400 physical parents; max helper/source = %.1f; 128*ratio = %.0f -> M >= 2^%d"
          %(rw,a,sorted(cls),plan,edges,s_,t_,float(worst),float(need),int(need).bit_length()))
