# Model L (even plant) T°_J and model E (one-point 2-cycle at y=B(1)): exhaustive small checks. stdlib.
def T(n): return n//2 if n%2==0 else (3*n+1)//2
J=2
def inE(n):  # n = 2*3^j, j>=J
    if n%2: return False
    m=n//2; j=0
    while m%3==0: m//=3; j+=1
    return m==1 and j>=J
def inK(n):  # n = 2^k 3^j, k>=1, j>=J
    k=0
    while n%2==0: n//=2; k+=1
    j=0
    while n%3==0: n//=3; j+=1
    return n==1 and k>=1 and j>=J
def To(n): return 3*n if inE(n) else T(n)
N=200000
bad=0
for n in range(1,N+1):
    x=n; steps=0
    if inK(n):
        # orbit must stay in K for 200 steps and be eventually increasing
        for _ in range(200):
            x=To(x); assert inK(x)
        assert x>n
    else:
        assert n%2==1 or not inK(n)
        while x!=1:
            assert To(x)==T(x) and not inK(x)
            x=To(x); steps+=1
            assert steps<10**4
print("model L: for n<=%d, T°=T off K, K invariant with no odd member, complement reaches 1"%N)
def it(f,n,k):
    for _ in range(k): n=f(n)
    return n
for p in range(1,3000):
    assert it(To,2**40*p-1,40)==3**40*p-1 and it(To,2**63*p-5,63)==3**42*p-5 and it(To,2**67*p-17,67)==3**43*p-25
print("model L: A,B,C identities hold for p<3000 (J=2)")
# model E
y=2**63-5
def Tp(n): return 2*y if n==y else T(n)
assert Tp(y)==2*y and Tp(2*y)==y
assert it(Tp,y,63)!=3**42-5 and it(T,y,63)==3**42-5
assert y%3==0 and 2**40*1<=y
# backward closure of K_E={2^k y}: an odd x with T(x)=2^k y needs 3x+1=2^(k+1) y, impossible as 3|y
print("model E: 2-cycle {y,2y}, y=B(1)=%d, 3|y, 2^40*1<=y (early), B identity broken at p=1 only"%y)
