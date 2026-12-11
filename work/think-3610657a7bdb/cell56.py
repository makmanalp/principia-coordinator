import sys, random
sys.path.insert(0,'<repo>/work/footprints')
from lib2 import *
random.seed(11)
m0=-4400737; n=19
def hc(h): return m0+2**19*9*(3*h+2)
print('c0',parent(m0),'m0 mod 288',m0%288,'mod 1728',m0%1728, 'mod 8',m0%8)
# helper as affine in B
print('c = ',2**19*27,'*B +',2**19*27*110+parent(m0))
for k in (54,55,56,57):
    h0=(-2*pow(3,-1,2**k))%2**k
    bad=0;fl=0;N=3000;pr=0;op=0
    for _ in range(N):
        u=random.randrange(1,2**random.choice([8,40,300]))
        h=h0+2**k*u
        if (3*h+2)%2**(k+1)==0 and k<56: continue   # exact shell k only for k<56
        B=parent(h); c=parent(hc(h))
        g=Tk(B,42)==Tk(c,61) and Tk(9*B-1,61)==Tk(9*c-1,80)
        bad+=not g
        f=FloorS(c); fl+=f; pr+= pexp(hc(h))==0; op+=Open(hc(h))
        assert c%9==1 and c%2304==2098 and c<2**30*B and c>0
    print('k',k,'samples',N,'meet failures',bad,'Floor',fl,'price1',pr,'Open',op)
# which Floor clause
t0=(m0-127)//288; print('127-image t0',t0,(m0-127)%288)
BIG=2**90*3**30
b2=parent(226+512*(t0+BIG)); 
hits=[(s,b2%s) for s,cs in FOOT.items() if b2%s in cs]
print('Foot gates hit by parent(226+512 t0):',[(s, c, 'v2',(s&-s).bit_length()-1) for s,c in hits])
print('A(c0)?',A(parent(m0+BIG)))
# variation of parent(226+512t): 147456 * 2^14 * (3h+2)
import math
var=147456*2**14*3  # per unit of h ; on cylinder 147456*2^14*2^56*u
for s,c in hits:
    print('gate modulus',s,'divides 147456*2^14*2^56 ?', (147456*2**14*2**56)%s==0, '; 3-part of s', s//(s&-s))
