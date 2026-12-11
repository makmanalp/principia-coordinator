from math import gcd
d=1091
def T(n): return n//2 if n%2==0 else (3*n+d)//2
def cyc(n):
    seen={};p=[];x=n
    while x not in seen: seen[x]=len(p);p.append(x);x=T(x)
    return min(p[seen[x]:]),seen[x]
B=619886; m=B//2
print('B',B,cyc(B),'9B-d',9*B-d,cyc(9*B-d))
print("n'=m",m,cyc(m),'gcd',gcd(m,d), 'm mod 4',m%4)
for g in range(0,9):
    v=3**g*m-d
    print(' g',g,'node 3^g m - d =',v,'cycle,preperiod',cyc(v),'3^g m mod 4 == d mod 4 (open jump)?',(3**g*m-d)%4==0)
# escalator check T^j(2^j u - d) = 3^j u - d
for j in range(1,12):
    for u in (1,7,309943*9):
        x=2**j*u-d
        if x>0:
            for _ in range(j): x=T(x)
            assert x==3**j*u-d
# jump normal form: c=4y+d: T^2(c-d)=y, T^2(3c-d)=9y+2d
for y in range(1,3000):
    c=4*y+d
    assert T(T(c-d))==y and T(T(3*c-d))==9*y+2*d
print('identities ok')
