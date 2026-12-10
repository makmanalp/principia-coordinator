import random
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,j):
    for _ in range(j): n=T(n)
    return n
ok=True
for t in list(range(200))+[random.getrandbits(b) for b in (64,300,900) for _ in range(50)]:
    k=12374+19683*t; B=10+144*k
    c1=10+144*(10300+16384*t); c2=10+144*(7725+12288*t)
    ok&= c1<B and c2<B and it(9*c1-1,18)==it(B,4) and it(9*c2-1,16)==it(9*B-1,4) and it(c1,6)==it(c2,4)
print('erichou height-11 identities hold on 350 samples:',ok)
