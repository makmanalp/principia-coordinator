import random,sys
sys.setrecursionlimit(100000)
def T(x): return (3*x+1)//2 if x&1 else x//2
def Tk(x,k):
    for _ in range(k): x=T(x)
    return x
s=107495424; S=3**18
# 1. identities row 18717
for t in list(range(0,300))+[960+6561*u for u in range(300)]+[random.randrange(10**30) for _ in range(300)]:
    n=113994523+s*t; B=196608*n+212362
    y=Tk(n,14); assert y==410843669+S*t
    assert Tk(9*B-1,30)==y-1
    lo=Tk(B,29); assert lo==91298593+86093442*t and lo<n and 196609*lo<=B
    assert B%144==10
for u in range(300):
    t=960+6561*u; n=113994523+s*t; B=196608*n+212362
    yy=80528665599+549755813888*u
    assert n==103309601563+705277476864*u and Tk(yy,25)==n and 196609*yy<=B and yy<n
print("identities ok")
# 2. merge lemma
for k in range(1,400):
    for _ in range(50):
        q=random.randrange(1,2**200)|1
        if q%4!=pow(3,k,4): q+=2
        assert q%4==pow(3,k,4)
        y=2**k*q-1
        assert Tk(y-1,k+2)==Tk(y,k+2), k
        # not merged earlier
        assert all(Tk(y-1,j)!=Tk(y,j) for j in range(k+2))
        # other class: no merge at k+2
        y2=2**k*(q+2)-1
        assert Tk(y2-1,k+2)!=Tk(y2,k+2)
print("lemma ok")
# k=2 other class descent: y=4q-1,q≡3 mod4 : T^4(y-1)=(3y-1)/16
for _ in range(1000):
    q=4*random.randrange(10**20)+3; y=4*q-1
    assert Tk(y-1,4)==(3*y-1)//16
print("k2 ok")
