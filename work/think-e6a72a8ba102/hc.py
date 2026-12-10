# Exact reconstruction of the high-contact progression of n-bc896176a9 and a transfer test to other cells.
from fractions import Fraction as Fr
from math import log2
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
def build(h,j,d,t,p=256,extra3=0,cof=0):
    """Solve for F=2^p*u: 3^(p-19)u=8571 mod 2^104, and backward chain
       x=9F-1, 3^d z-1=2^t x, X=2^d z-1, 2X+1=3^(j-1)u1, q=2^j u1-1=3^(h+2)w, f=2^h w=17+243k, 243|k."""
    m2=2**104; u0=(8571*pow(3,-(p-19),m2))%m2
    # F = 2^p*(u0+m2*a); unknown a ; impose ternary conditions stage by stage: a = a0 + mod*s
    a0,mod=0,1
    def F(a): return 2**p*(u0+m2*a)
    def lift(val,e):
        # val(a) affine integer-valued on a=a0+mod*s ; need val = 0 mod 3^e
        nonlocal a0,mod
        v0=val(a0); v1=val(a0+mod)-v0
        g=3**e
        # v1 may share powers of 3 with g
        import math
        c=math.gcd(v1,g)
        assert v0%c==0,(v0%c,c)
        s=(-(v0//c)*pow(v1//c,-1,g//c))%(g//c)
        a0=a0+mod*s; mod=mod*(g//c)
    lift(lambda a:2**t*(9*F(a)-1)+1,d)
    z=lambda a:(2**t*(9*F(a)-1)+1)//3**d
    lift(lambda a:2**(d+1)*z(a)-1,j-1)
    u1=lambda a:(2**(d+1)*z(a)-1)//3**(j-1)
    lift(lambda a:2**j*u1(a)-1,h+2)
    w=lambda a:(2**j*u1(a)-1)//3**(h+2)
    lift(lambda a:2**h*w(a)-17,10+extra3)
    a=a0+mod*cof
    k=(2**h*w(a)-17)//243
    return dict(F=F(a),k=k,w=w(a),u1=u1(a),z=z(a),mod=mod,stride_k=None)
def check(h,j,d,t,p=256,cof=0,verbose=True):
    r=build(h,j,d,t,p,cof=cof); k=r['k']; Fv=r['F']
    assert k>0 and k%243==0
    B=10+144*k; f=17+243*k; n=4*B-1
    assert v2(f)==h and v2(3**(h+2)*(f>>h)+1)==j
    L=h+j+7
    x=n; odd=0; mn=None
    for i in range(L):
        odd+=x%2; x=T(x); assert x>=n
    X=x; assert v2(X+1)==d or v2(X+1)>d
    for i in range(d): assert x%2==1; x=T(x); assert x>=n
    for i in range(t): assert x%2==0; x=T(x); assert x>=n,(i)
    assert x==9*Fv-1
    assert (16*Fv-2)%27==0
    C=(16*Fv-2)//27; assert C%144==10
    # 9C-1 --OHOO--> x
    y=9*C-1; 
    for want in (1,0,1,1): assert y%2==want; y=T(y)
    assert y==x
    # IIDIII endpoint: (64x-251)/243 = 4C-1
    assert (64*x-251)%243==0 and (64*x-251)//243==4*C-1
    lam=Fr(C,B)
    if verbose: print(f"h={h} j={j} d={d} t={t}: prefix L={L} odd={odd}; steps 9B-1->x = {L-2+d+t}; C/B={float(lam):.6f}; bits(n)={n.bit_length()}; 2B<3C<3B: {2*B<3*C<3*B}")
    return dict(x=x,B=B,C=C,n=n,lam=lam,F=Fv)
base=check(96,429,176,408)
c1=check(96,429,176,408,cof=1)
print('lam cof0/cof1',float(base['lam']),float(c1['lam']))
