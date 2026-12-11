import sys, random
sys.path.insert(0,'<repo>/work/footprints')
from lib2 import *
random.seed(14)
m0=-4400737
def hc(h): return m0+2**19*9*(3*h+2)
k=51; h0=(-2*pow(3,-1,2**k))%2**k
def aff(f):
    a=f(0); b=f(1)-a
    return (a,b) if all(f(z)==a+z*b for z in (2,3,5,12345,2**70+1,3**50)) else None
Bf=lambda z: parent(h0+2**k*z); cf=lambda z: parent(hc(h0+2**k*z))
print('h =',h0,'+ 2^51 z');print('B',aff(Bf));print('h_c',aff(lambda z: hc(h0+2**k*z)));print('c',aff(cf))
for name,X,Y in (('arm1 B~c',Bf,cf),('arm2 9B-1~9c-1',lambda z:9*Bf(z)-1,lambda z:9*cf(z)-1)):
    for i in range(0,70):
        fa=aff(lambda z: Tk(X(z),i)); fb=aff(lambda z: Tk(Y(z),i+19))
        if fa and fb and fa==fb:
            print(name,'first affine meeting: T^%d = T^%d ='%(i,i+19),fa); break
    else: print(name,'no affine meeting found')
    # max affine depth
    d=max(i for i in range(0,120) if aff(lambda z: Tk(X(z),i))); print('  caller side affine up to',d)
