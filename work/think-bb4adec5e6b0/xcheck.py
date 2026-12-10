# cross-check chain absorption time against direct 2-adic orbit comparison
import random
def chain(bits,k):
    e=k;p=0
    for t,b in enumerate(bits):
        odd=p&1
        if e>0:
            if not odd: p=(p+3**e-1)//2 if b else 3*p//2
            elif not b: e+=1; p=(3*p+3**e)//2
            else: e-=1; p=(p-1)//2
        else:
            S=3**(-e)
            if not odd: p=(p+1-S)//2 if b else 3*p//2
            elif not b:
                e+=1; p=(p+1)//2
                if e==1: p*=3
            else: e-=1; p=3*(p-S)//2
        if e==0 and p==0: return t+1
    return None
def direct(A,k,P,L):
    u=A; v=A*pow(3**k,-1,1<<P)%(1<<P)
    for t in range(L+1):
        M=1<<(P-t)
        if (u-v)%M==0 and t>0: return t
        u=(3*u//2 if u%2==0 else (u+1)//2)%(M>>1)
        v=(3*v//2 if v%2==0 else (v+1)//2)%(M>>1)
    return None
random.seed(1); P=700; L=500; n=0; hits=0
for it in range(3000):
    A=random.getrandbits(P)|5; A=A&~7|5
    bits=[];u=A
    for t in range(L+1):
        bits.append(u&1); u=3*u//2 if u%2==0 else (u+1)//2
    k=random.randrange(1,12)
    c=chain(bits,k); d=direct(A,k,P,L)
    assert c==d,(A,k,c,d); n+=1; hits+= c is not None
print('agree on',n,'samples; absorbed',hits)
# known class: A=101941 mod 2^18, k=7 -> absorbed at 18
A=101941+(random.getrandbits(300)<<18); bits=[];u=A
for t in range(40):
    bits.append(u&1); u=3*u//2 if u%2==0 else (u+1)//2
print('101941 class, k=7: absorbed at',chain(bits,7))
