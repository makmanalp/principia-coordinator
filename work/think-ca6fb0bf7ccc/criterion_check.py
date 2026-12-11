"""Exact-integer replay of the leaf criterion (note section 1).
Word w in {a,b}^i (j letters b), paid step at level e. C from: c=0; a: c->2c; b: c->2c+3^j', j'->j'+1; C=2c+3^j, J=j+e+1.
Claims checked: (i) for n = C/2^(i+1) mod 3^J all moves are integral and v=(2^(i+1) n - C)/3^J;
(ii) with n = 3 mod 4, the first i+3 parities of v equal those of y'=-(2^(i+1)+C)/3^J in Z_2, and
T^k(v) = 3^(q_k-J) 2^(i+1-k) (n+1) + T^k(y') for k<=i+3."""
import random
from fractions import Fraction as F
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def par2(y):  # parity of rational with odd denominator
    return (y.numerator*pow(y.denominator,-1,2))%2
def TQ(y): return y/2 if par2(y)==0 else (3*y+1)/2
random.seed(1); checked=0
for trial in range(20000):
    e=random.randint(1,5); i=random.randint(0,14); w=[random.choice('aab') for _ in range(i)]
    c=0; j=0
    for ch in w:
        if ch=='a': c=2*c
        else: c=2*c+3**j; j+=1
    C=2*c+3**j; J=j+e+1; mod=3**J
    xi=(C*pow(2**(i+1),-1,mod))%mod
    # n = xi mod 3^J, n = 3 mod 4
    n=xi
    while n%4!=3: n+=mod
    n+=4*mod*random.randint(0,50)
    x=n; ok=True
    for ch in w:
        if ch=='a': x=2*x
        else:
            assert (2*x-1)%3==0, (w,n); x=(2*x-1)//3
    assert (2*x-1)%3**(e+1)==0
    v=(2*x-1)//3**(e+1); assert v*mod==2**(i+1)*n-C
    y=F(-(2**(i+1)+C),mod); q=0; vv=v; yy=y
    for k in range(1,i+4):
        assert vv%2==par2(yy)
        q+=vv%2; vv=T(vv); yy=TQ(yy)
        assert F(vv)==F(3**q*2**(i+1)*(n+1),mod*2**k)+yy
    checked+=1
print('words checked',checked,'all identities exact')
