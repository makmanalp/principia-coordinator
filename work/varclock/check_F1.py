"""Exact check of family F1: 3y+14 = 2^N w, N>=7, w odd, w = (-1)^N mod 4
  =>  T^(N+2)(y) = T^(N+2)(9y-1) = (3^(N-4) w - 1)/4, and N+2 is the least such clock (class level).
Also restricted to the cell y = 62 mod 216. Stdlib, exact integers."""
import random
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,k):
    for _ in range(k): n=T(n)
    return n
rnd=random.Random(7); tested=0; incell=0
for N in range(7,260):
    for trial in range(60):
        # w odd, w=(-1)^N mod 4, and 2^N w = 14 mod 3  (so that y is an integer)
        while True:
            w=rnd.getrandbits(rnd.choice((8,40,300)))|1
            if w%4!=(1 if N%2==0 else 3): continue
            if (2**N*w-14)%3: continue
            break
        y=(2**N*w-14)//3
        assert y>0 and (3*y+14)==2**N*w
        a,b=y,9*y-1
        first=None
        for k in range(1,N+3):
            a,b=T(a),T(b)
            if a==b and first is None: first=k
        assert a==b==(3**(N-4)*w-1)//4,(N,w)
        assert first==N+2,(N,w,first)   # pointwise: no earlier numerical coincidence either
        tested+=1
        if y%216==62: incell+=1
print("F1 ok:",tested,"members, N=7..259; in cell 62 mod 216:",incell)
# exhaustive small: every y<2^22 with y=62 mod 216: F1 membership  <=> state path EOOEEOO O^n EE
cnt=0;tot=0
for y in range(62,1<<22,216):
    tot+=1
    v=3*y+14; N=(v&-v).bit_length()-1; w=v>>N
    if N>=7 and w%4==(1 if N%2==0 else 3):
        cnt+=1
        assert it(y,N+2)==it(9*y-1,N+2)
print("cell members below 2^22:",tot,"in F1:",cnt,"share",cnt/tot,"(2-adic share of F1 in the cell = 1/32)")
# density of v2(3y+14)>=7 within the cell
