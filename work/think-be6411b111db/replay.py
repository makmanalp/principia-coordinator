# Exact integer replay of the candidate receiver on phase r=0 (e=11n), second halving H in {2,3}:
#   word  w = D^(H-2) I D  I^J  D  (I D I)^k   applied to W, with k = floor((7n+3)/2).
# Checks every I is legal on the actual integer, that the endpoint Q is a positive integer,
# that T^len(Q) = W (so Q is a genuine shortcut ancestor of W, which is in the orbit of v), and 38*Q < B.
import sys, random
from fractions import Fraction as Fr
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def crt(a1,m1,a2,m2):
    return (a1+m1*(((a2-a1)*pow(m1,-1,m2))%m2))%(m1*m2)
def instance(n,J,H,seed,cls=None):
    e=11*n; U=7*n
    # 3^U m - 15 = 2^(J+1) t,  t odd,  3^J t - 1 = 2^H * odd
    tm=(pow(3,-J,2**(H+1))*(1+2**H))%2**(H+1)        # t mod 2^(H+1)
    mod2=2**(J+1+H+1)
    m2=((2**(J+1)*tm+15)*pow(3,-U,mod2))%mod2         # m mod 2^(J+H+2)
    if cls is None: cls=pow(2,e,3)                    # physical: 3j+2 = 2^(e-5) m/81, so m/81 = 2^e mod 3
    m3=81*cls
    m=crt(m2,mod2,m3,243)
    rnd=random.Random(seed); m+=mod2*243*rnd.randrange(0,10**6)
    assert m%2==1 and m%243==81*cls
    v=2**e*m-17; B=(1+8*v)//27; assert 27*B==1+8*v
    return e,U,m,v,B
def run(n,J,H,seed=0,verbose=False,cls=None):
    e,U,m,v,B=instance(n,J,H,seed,cls)
    x=v
    for _ in range(e): x=T(x)
    Dp=x; assert Dp==-17+3**U*m and Dp%2==0
    E=T(Dp); assert (E+1)%2**J==0 and ((E+1)>>J)%2==1
    x=E
    for _ in range(J): assert x%2==1; x=T(x)
    Z=x; assert Z%2**H==0 and (Z>>H)%2==1
    W=Z>>H
    k=(7*n+3)//2
    word='D'*(H-2)+'ID'+'I'*J+'D'+'IDI'*k
    mm=m//81
    Qf=2**(3*k)*3**(7*n+3-2*k)*mm-7
    q=W; best=None
    for idx,ch in enumerate(word):
        if ch=='D': q=2*q
        else:
            assert q%3==2,(n,J,H,idx,ch); q=(2*q-1)//3
        assert q>0
    Q=q
    assert Q==Qf
    y=Q
    for _ in range(len(word)): y=T(y)
    assert y==W
    ok=38*Q<B
    slope=Fr(Q+7,B+5)
    if verbose: print(f"n={n} e={e} J={J} H={H} digits(B)={len(str(B))} len(word)={len(word)} I's={word.count('I')} (Q+7)/(B+5)={float(slope):.3e} floor(10^6*38Q/B)={10**6*38*Q//B} paid={ok}")
    return ok,slope
bad=set(); cnt=0
for H in (2,3,4,5,9):
    for n in list(range(0,61))+[100,150]:
        for J in (1,2,3,11,12,37,107):
            for cls in (1,2):
                for seed in (0,1):
                    ok,sl=run(n,J,H,seed,verbose=(seed==0 and cls==pow(2,11*n,3) and J==107 and H==2 and n in (10,11,12,32,43)),cls=cls); cnt+=1
                    if n%2==0: assert sl==Fr(1,2**(n//2))
                    else: assert sl==Fr(2,3*2**((n-1)//2))
                    if not ok: bad.add(n)
print("instances replayed:",cnt,"; n with 38Q>=B:",sorted(bad))
