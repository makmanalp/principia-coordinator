def T(x): return x//2 if x%2==0 else (3*x+1)//2
def it(x,n):
    for _ in range(n): x=T(x)
    return x
# 1. blindness: Dumdum9 class cell holds at negative integers
bad=0
for t in range(-2000,2000):
    s=4+8*t
    X=9*(82+288*(679+1024*s))-1; Y=9*(82+288*(143+216*s))-1
    if not (it(X,18)==it(Y,11)==309788+531441*t): bad+=1
    if it(82+288*(679+1024*s),11)!=it(82+288*(143+216*s),4): bad+=1
print("cell identities failing on t in [-2000,2000):",bad)
# negative member: caller h<0, do the arms themselves meet?
def cyc(x):
    seen=set()
    while x not in seen: seen.add(x); x=T(x)
    c=[x]; y=T(x)
    while y!=x: c.append(y); y=T(y)
    return max(c)
import collections
cnt=collections.Counter()
for t in range(-2000,0):
    h=679+1024*(4+8*t); B=82+288*h
    cnt[(cyc(B),cyc(9*B-1))]+=1
print("negative members of the same cell: (cycle of B, cycle of 9B-1) counts:",dict(cnt))
# 2. shell formula at anchor -1
ok=True
import random
for k in range(26,120):
    u=random.randrange(1,10**9)
    B=288*2**k*u-206
    lo=it(B,k+5); 
    # find m with lo = 3^m * c*u - 1
    v=lo+1; assert v%u==0; v//=u; m=0
    while v%3==0: v//=3; m+=1
    up=it(9*B-1,k+5)
    if k<30 or k>116: print(k,"lower: %d*3^%d*u-1"%(v,m),"m-k=",m-k)
    # shell transfer lower arm: T^{k+5}B_k(3u') = T^{k+6}B_{k+1}(u')
    u2=random.randrange(1,10**9)
    if it(288*2**k*3*u2-206,k+5)!=it(288*2**(k+1)*u2-206,k+6): ok=False
print("lower-arm shell transfer T^(k+5)B_k(3u)=T^(k+6)B_(k+1)(u) all k:",ok)
# upper-arm constants: T^{k+5}(9B-1) = 3^{o}*a*u + z
for k in range(40,52):
    B1=288*2**k*1-206; B2=288*2**k*2-206
    a=it(9*B2-1,k+5)-it(9*B1-1,k+5); z=it(9*B1-1,k+5)-a
    o=0
    while a%3==0: a//=3; o+=1
    print(k,"upper: slope %d*3^%d"%(a,o),"z=",z)
