import sys, random
sys.path.insert(0,'<repo>/work/footprints')
from lib2 import *
random.seed(12)
m0=-4400737
def hc(h): return m0+2**19*9*(3*h+2)
c0=parent(m0); BIG=288*2**90*3**30
for name,I in (('ExtraCheap',XC),('Interior',INT)):
    for s,cs in I.items():
        if (c0+BIG)%s in cs:
            v2=(s&-s).bit_length()-1; t=s>>v2; v3=0
            while t%3==0: t//=3; v3+=1
            print(name,'gate modulus 2^%d 3^%d'%(v2,v3),'residue',(c0+BIG)%s, 'rest',t)
for k in range(44,58):
    h0=(-2*pow(3,-1,2**k))%2**k
    bad=fl=N=0
    for _ in range(4000):
        u=random.randrange(1,2**random.choice([8,40,300]))|1   # exact shell: 3h+2 = 2^k * odd
        h=h0+2**k*u
        # make 3h+2 = 2^k*odd : h0 is -2/3 mod 2^k; (3h+2)/2^k parity depends on u; filter
        if ((3*h+2)>>k)%2==0: continue
        N+=1
        B=parent(h); c=parent(hc(h))
        g=Tk(B,42)==Tk(c,61) and Tk(9*B-1,61)==Tk(9*c-1,80)
        bad+=not g
        fl+= FloorS(c) and pexp(hc(h))==0 and Open(hc(h))
    print('exact shell',k,'samples',N,'meet failures',bad,'Floor&price1&Open',fl)
