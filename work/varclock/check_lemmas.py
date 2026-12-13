"""Exact checks (stdlib): Lemma B, Lemma A, and the caller form of F1.
 Lemma B: u>=1, u+1 = 2^n w, w odd, w = 3^(n+1) mod 4  =>  T^(n+2)(u) = T^(n+2)(3u+2) = (3^(n+1) w - 1)/4.
 Lemma A: v>=1, u = 3v+2, u+1 = 2^n w, w odd, w = 3^n mod 4 =>  T^(n+2)(u) = T^(n+2)(v) = (3^n w - 1)/4.
 Caller form: B = 82 mod 288, y = (3B+2)/4, 9B+62 = 2^M w, M>=9, w odd, w = (-1)^M mod 4
       =>  T^M(y) = T^M(9y-1),  T^(M+2)(B) = T^(M+5)(8B+2)."""
import random
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,k):
    for _ in range(k): n=T(n)
    return n
def split(x):
    n=(x&-x).bit_length()-1
    return n,x>>n
nB=nA=0
for u in range(1,400000):
    n,w=split(u+1)
    if w%4==pow(3,n+1,4):
        assert it(u,n+2)==it(3*u+2,n+2)==(3**(n+1)*w-1)//4; nB+=1
    if u%3==2 and w%4==pow(3,n,4):
        v=(u-2)//3
        if v>=1:
            assert it(u,n+2)==it(v,n+2)==(3**n*w-1)//4; nA+=1
rnd=random.Random(3)
for _ in range(4000):
    n=rnd.randrange(0,400); w=rnd.getrandbits(rnd.choice((5,60,500)))|1
    if w%4!=pow(3,n+1,4): w+=2
    u=2**n*w-1
    if u>=1: assert it(u,n+2)==it(3*u+2,n+2); nB+=1
print("Lemma B ok on",nB,"; Lemma A ok on",nA)
# caller form, exhaustive over B=82+288h below 2^27 and random big
c=tot=0
def caller(B):
    y=(3*B+2)//4; assert it(B,2)==y
    M,w=split(9*B+62)
    if M>=9 and w%4==(1 if M%2==0 else 3):
        assert it(y,M)==it(9*y-1,M)
        assert it(B,M+2)==it(8*B+2,M+5)
        return 1
    return 0
for B in range(82,1<<27,288):
    tot+=1; c+=caller(B)
print("callers B=82+288h below 2^27:",tot,"in the family:",c,"share",c/tot,"(expected 1/32 =",1/32,")")
big=0
for _ in range(200000):
    B=82+288*rnd.getrandbits(rnd.choice((64,200)))
    big+=caller(B)
print("random 64/200-bit callers in family (all pass):",big)
