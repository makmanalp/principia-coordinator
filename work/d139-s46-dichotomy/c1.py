# Independent exact checks for the S46 H/D dichotomy note. stdlib only.
from fractions import Fraction
import math
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(f,n,k):
    for _ in range(k): n=f(n)
    return n
# (1) identities
for p in list(range(1,2000))+[12345,10**9+7,2**70+3]:
    assert it(T,2**40*p-1,40)==3**40*p-1
    assert it(T,2**63*p-5,63)==3**42*p-5
    assert it(T,2**67*p-17,67)==3**43*p-25
print("identities ok")
# (2) orbit of y=B(1)
y=2**63-5; assert y%3==0
n=y; k=0; first40=None
while n!=1:
    n=T(n); k+=1
    if first40 is None and n<2**40: first40=(k,n)
print("B(1) reaches 1 after",k,"steps; first below 2^40 at step,value",first40)
assert it(T,y,142)==1006292988113
# (3) dlog of -5 base 3 mod 2^63 (order of 3 is 2^61)
m=2**63; assert pow(3,2**61,m)==1 and pow(3,2**60,m)!=1
# lift bit by bit: find j with 3^j = -5 mod 2^n
j=None
for cand in range(0,2):  # mod 8: 3^1=3=-5 mod 8
    if pow(3,cand,8)==(-5)%8: j=cand
assert j is not None
order=2  # order of 3 mod 8
for n in range(4,64):
    mod=2**n
    # order of 3 mod 2^n is 2^(n-2); candidates j, j+order(prev)
    if pow(3,j,mod)!=(-5)%mod:
        j+=order
    assert pow(3,j,mod)==(-5)%mod, n
    order=2**(n-2)
j0=j; print("j0 = dlog_3(-5) mod 2^63 =",j0,"(mod 2^61), log2 j0 = %.3f"%math.log2(j0))
assert pow(3,j0,m)==m-5 and 0<=j0<2**61
# window: planted class K_J={2^k 3^j: j>=J}, M=3^J; H at K iff exists j>=J, j=j0 mod 2^61, with p=(3^j+5)/2^63 <= floor(3^J/2^40)
def Hholds(J):
    # least j>=J with j = j0 mod 2^61
    j=J+((j0-J)%(2**61))
    p=(3**j+5)//2**63
    return p<=3**J//2**40, j-J
# test offsets c=j-J in 0..20 using J=j0-c is astronomically large (3^j0 not computable). Use ratio test instead:
# p<=floor(3^J/2^40)  <=>  3^j+5 <= 2^63*floor(3^J/2^40). With j=J+c: need 3^c*3^J+5 <= 2^63*floor(3^J/2^40).
# For J>=41 (3^J>2^64): floor(3^J/2^40) in (3^J/2^40-1, 3^J/2^40], so condition holds if 3^c < 2^23*(1-2^40/3^J) - tiny, fails if 3^c>2^23.
for c in range(0,18): print(c, 3**c, 3**c<2**23, end=" | ")
print()
print("3^14 =",3**14,"< 2^23 =",2**23,"< 3^15 =",3**15)
