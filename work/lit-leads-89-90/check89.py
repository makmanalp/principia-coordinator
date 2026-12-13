# exact-integer checks of Novgorodtsev's clock vs Lemma A of n-d1cff09db8 (our own code)
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def F(x): return x//2 if x%2==0 else 3*x+1
def Tn(x,k):
    for _ in range(k): x=T(x)
    return x
def Fn(x,k):
    for _ in range(k): x=F(x)
    return x
def v2(n):
    k=0
    while n%2==0: n//=2;k+=1
    return k
cnt=dict(e1=0,e2=0)
for a in range(1,1<<15,2):
    t=v2(a+1); u=(a+1)>>t
    e=v2(3**t*u-1); n=2*a
    if e==1:
        cnt['e1']+=1
        Y=3*((3**t*u-1)//2)+1
        assert Fn(n,2*t+3)==Fn(n+1,2*t+3)==Y
        assert all(Fn(n,j)!=Fn(n+1,j) for j in range(2*t+3))
        assert Tn(n,t+3)==Tn(n+1,t+3)==Y//2
        assert all(Tn(n,j)!=Tn(n+1,j) for j in range(t+3))
    else:
        cnt['e2']+=1
        # Lemma A pair (a, 3a+2) = state big=3*small+2; case e>=2 is the tower jump x, 9x+2
        x=(3**t*u-1)//4
        assert T(n+1)==3*a+2 and T(n)==a
        assert Tn(a,t+2)==x and Tn(3*a+2,t+2)==9*x+2
        # no meeting of the shift-1 pair within t+3 steps? record first meeting if any
print(cnt)
# e=1 case equals case (a) of n-d1cff09db8 Lemma A: after one T step the pair is (a, 3a+2); T^{t+2} meet
for a in range(1,1<<15,2):
    t=v2(a+1);u=(a+1)>>t
    if v2(3**t*u-1)==1: assert Tn(a,t+2)==Tn(3*a+2,t+2)
# Dingus35 theorem sanity (independent re-statement): y with 3y+14=2^N w, N>=7
import random
ok=0
for _ in range(20000):
    N=random.randint(7,40); w=random.randrange(1,1<<30,2)
    s=2**N*w-14
    if s%3: continue
    y=s//3
    if y<1: continue
    if w%4==(1 if N%2==0 else 3):
        assert Tn(y,N+2)==Tn(9*y-1,N+2)==(3**(N-4)*w-1)//4
    else:
        x=(3**(N-5)*w-1)//4
        assert Tn(9*y-1,N+2)==x and Tn(y,N+2)==9*x+2
    ok+=1
print('node87/97 theorem checks',ok)
