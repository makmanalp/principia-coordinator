import random
from fractions import Fraction as F
def T(x): return (3*x+1)//2 if x&1 else x//2
def Tk(x,k):
    for _ in range(k): x=T(x)
    return x
s=107495424
def paid(u):
    t=960+6561*u; n=113994523+s*t;B=196608*n+212362;y=Tk(n,14)
    up=9*B-1; assert Tk(up,30)==y-1
    def adj(g,c,cn):  # T^c(up)=g-1, T^cn(n)=g, g odd
        k=((g+1)&-(g+1)).bit_length()-1; q=(g+1)>>k
        if q%4==pow(3,k,4):
            assert Tk(up,c+k+2)==Tk(n,cn+k+2); return True
        if k<=2:
            d=Tk(up,c+k+2); assert 196609*d<=B and d>0; return True
        return False
    if y%2==1: return adj(y,30,14)
    if y%4==2:
        g=Tk(y,2); assert Tk(up,32)==g-1
        if g%2==1: return adj(g,32,16)
    return False
N=1<<16
c=sum(paid(u) for u in range(N)); print(F(c,N), float(F(c,N)), 35/64)
c=sum(paid(random.randrange(2**90)) for u in range(20000)); print(c/20000)
