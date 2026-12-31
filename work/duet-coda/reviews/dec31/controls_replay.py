def T(n): return n//2 if n%2==0 else (3*n+1)//2
def v2(n): return (n&-n).bit_length()-1
# I4-A: odd n>=3 all-odd increasing
def A(n):
    if n%2==0: return n//2
    return (3*n+1)//2 if n%4==3 else (3*n-1)//2
ok=all(A(n)%2==1 and A(n)>n for n in range(3,200001,2)); print('I4-A all-odd increasing for odd 3..2e5:',ok)
# A-ray from 3, B-edits below 2^k
ray=[3]
while ray[-1]<2**81: ray.append(A(ray[-1]))
edits=[m for m in ray if m%4==1]
print('A-ray:',ray[:9],' B-edit counts below 2^k, k=10..80:',[sum(1 for m in edits if m<2**k) for k in range(10,81,10)])
E=set(edits)
def B(n): return (3*n-1)//2 if n in E else T(n)
x=3; seq=[x]
for _ in range(8): x=B(x); seq.append(x)
print('B from 3:',seq, ' each edit differs from T by 1:', all(abs(B(m)-T(m))==1 for m in edits[:50]))
# G_m^+
def G(n,m):
    if n%2==1 and v2(n+1)==m: return T(n)+2**(m-1)
    return T(n)
idok=all(G(2**m*z-1,m)==2**m*(-(-3*z//2))-1 for m in range(2,11) for z in range(1,3000))
print('G_m identity m=2..10, z<3000:',idok)
def par(f,n,k):
    w=[]
    for _ in range(k): w.append(n%2); n=f(n)
    return w
sep=[]
for m in range(2,11):
    first=None; dmin=None
    for n in range(1,2**(m+3)):
        for d in range(1,40):
            if par(lambda y:G(y,m),n,d)!=par(T,n,d):
                if dmin is None or d<dmin: dmin,first=d,n
                elif d==dmin and n<first: first=n
                break
    sep.append((m,dmin,first,2**m-1))
print('least separating depth / first input vs 2^m-1:',sep)
# L_m from 31 at m=5
def L(n,m=5):
    k=(n+1).bit_length()-1
    if n+1==2**k and k>=m and k%m==0 and ((k//m)&(k//m-1))==0: return 2**(2*k)-1
    return T(n)
x=31; bl=[x.bit_length()]
for _ in range(7): x=L(x); bl.append(x.bit_length())
print('L_5 bit lengths from 31:',bl)
# flip worlds
def flipT(n,r,M):
    if n%2==0: return n//2
    return (3*n-1)//2 if n%M==r else (3*n+1)//2
def passes(n,r,M,cap):
    seen=set()
    while n<cap:
        if n in seen: return False
        seen.add(n); n=flipT(n,r,M)
    return True
print('flip 5 mod 8, starts 0..16383 passing 2^60:',sum(passes(n,5,8,2**60) for n in range(16384)))
print('flip 21 mod 32, starts 0..1023 passing 2^48:',sum(passes(n,21,32,2**48) for n in range(1024)))
print('flip 21 mod 32, starts 1..1024 passing 2^48:',sum(passes(n,21,32,2**48) for n in range(1,1025)))
# 183 seam
x=183; odds=[]
while len(odds)<14:
    if x%2: odds.append(x)
    x=T(x)
print('odd orbit of 183:',odds)
print('445+2*377-2*233-4*183 =',445+2*377-2*233-4*183,' 167+283 vs 175+275:',167+283,175+275)
