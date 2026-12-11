import sys, random
sys.path.insert(0,'<repo>/work/footprints')
from lib2 import *
random.seed(13)
m0=-4400737
def hc(h): return m0+2**19*9*(3*h+2)
for k in range(49,58):
    h0=(-2*pow(3,-1,2**k))%2**k
    bad=0
    for _ in range(6000):
        h=h0+2**k*random.randrange(0,2**random.choice([6,40,300]))
        B=parent(h); c=parent(hc(h))
        bad+= not (Tk(B,42)==Tk(c,61) and Tk(9*B-1,61)==Tk(9*c-1,80))
    print('cylinder 2^%d | 3h+2: failures %d / 6000'%(k,bad))
# affine forms on K=52: h = h0 + 2^52 z
k=52; h0=(-2*pow(3,-1,2**k))%2**k
def aff(f): a=f(0); b=f(1)-a; assert f(5)==a+5*b and f(12345)==a+12345*b; return a,b
print('h0',h0)
print('B', aff(lambda z: parent(h0+2**k*z)))
print('c', aff(lambda z: parent(hc(h0+2**k*z))))
print('T^42 B', aff(lambda z: Tk(parent(h0+2**k*z),42)), 'T^61 c', aff(lambda z: Tk(parent(hc(h0+2**k*z)),61)))
print('T^61(9B-1)', aff(lambda z: Tk(9*parent(h0+2**k*z)-1,61)), 'T^80(9c-1)', aff(lambda z: Tk(9*parent(hc(h0+2**k*z))-1,80)))
print('h_c', aff(lambda z: hc(h0+2**k*z)))
# Shield-ball members (Foot) in shells 52..100: sample check incl. F1 remaining mask
BALLS=[(509778,3**12),(1218366,3**13),(2502526,3**14),(9649223,3**15),(3344935,3**15),(31090187,3**17)]
cnt=rem=ok=0
for r,M in BALLS:
    for _ in range(40):
        kk=random.randrange(52,101); hh=(-2*pow(3,-1,2**kk))%2**kk
        x=hh+2**kk*random.randrange(1,10**5)
        x=x+2**kk*((r-x)*pow(2**kk,-1,M)%M)
        cnt+=1; rem+=F1(x)
        B=parent(x); c=parent(hc(x))
        ok+= Foot(B) and Tk(B,42)==Tk(c,61) and Tk(9*B-1,61)==Tk(9*c-1,80) and FloorS(c) and pexp(hc(x))==0 and Open(hc(x)) and c<2**30*B
print('ball members',cnt,'in F1 mask',rem,'paid-conditions ok',ok)
