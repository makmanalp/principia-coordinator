# exact checks for the row-17311 family B_q
import sys
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v_of(q):
    H=3**(q-2); m=3**q
    return (-2*pow(pow(2,H+4,m),-1,m))%m
for q in range(6,13):
    H=3**(q-2); v=v_of(q); D=H+4
    kap=13 if q%2==0 else 7
    assert v==(kap*3**(q-1)+1)//8 and (kap*3**(q-1)+1)%8==0, q
    B=16*2**H*v-6; U=9*B-1
    assert B%144==10 and (B+8)%3**q==0
    # 3-adic valuation of B+8
    t=B+8; e=0
    while t%3==0: t//=3; e+=1
    # lower window
    x=B; ok=True
    for i in range(D+1):
        if i>=4: ok&=(x+1==2**(D-i)*v*3**(i-3))
        if i<D: x=T(x)
    L=x; assert ok and L==3**(H+1)*v-1
    # upper
    y=U; off=-55; b=0
    for j in range(D):
        assert y%2==off%2
        if y%2: b+=1
        y=T(y); off=T(off)
    assert y-off==9*3**b*v
    print(q,"H",H,"kappa",kap,"v3(B+8)",e,"upper: b_D",b,"u_D",off,"D%11",D%11, "bits B",B.bit_length())
# 3-adic digits beyond q: compare G_q=(B_q+8)/3^q across q of same parity
def G(q):
    H=3**(q-2); v=v_of(q); return (16*2**H*v+2)//3**q
for q in range(6,11):
    a=G(q); b=G(q+2)
    d=a-b; e=0
    while d%3==0 and d: d//=3; e+=1
    print("q",q,"vs",q+2,"G agree mod 3^",e, "G mod 27:",a%27)
