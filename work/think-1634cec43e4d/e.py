import random
def T(x): return (3*x+1)//2 if x&1 else x//2
def Tk(x,k):
    for _ in range(k): x=T(x)
    return x
s=107495424; S=3**18; cnt=0
for k in range(1,121):
    for trial in range(6):
        # want y=410843669+S*t ≡ -1 + 2^k q (mod 2^(k+2)), q ≡ 3^k mod 4 ; t ≡ 960 mod 6561
        q0=pow(3,k,4); M=2**(k+2)
        t2=((-1+2**k*q0-410843669)*pow(S,-1,M))%M
        # CRT with 960 mod 6561
        t=(t2+M*(((960-t2)*pow(M,-1,6561))%6561))
        t+=M*6561*random.randrange(0,2**40)
        assert t%6561==960 and t%M==t2
        u=(t-960)//6561
        n=113994523+s*t; B=196608*n+212362; y=Tk(n,14)
        assert (y+1)%2**k==0 and ((y+1)>>k)%4==q0
        assert Tk(9*B-1,32+k)==Tk(n,16+k)          # merge of upper arm with source orbit
        assert all(Tk(9*B-1,30+j)!=Tk(n,14+j) for j in range(k+2))
        yy=80528665599+549755813888*u
        assert Tk(yy,25)==n and 196609*yy<=B and yy>0
        lo=Tk(B,29); assert 196609*lo<=B and lo>0
        # forced prefix of n noncontracting through 16+k
        x=n;o=0
        for j in range(1,17+k):
            o+=x&1; x=T(x); assert 3**o>=2**j
        cnt+=1
# k=2 other class: descent
for trial in range(2000):
    u=random.randrange(2**50); t=960+6561*u
    n=113994523+s*t; B=196608*n+212362; y=Tk(n,14)
    if (y+1)%4==0 and (y+1)%8 and ((y+1)//4)%4==3:
        d=Tk(9*B-1,34); assert d==(3*y-1)//16 and 196609*d<=B; cnt+=1
    if y%4==1:
        d=Tk(9*B-1,32); assert d==(y-1)//4 and 196609*d<=B
print('ok',cnt)
