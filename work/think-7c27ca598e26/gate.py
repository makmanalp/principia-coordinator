# exact check: literal gate d=10+288k: T(d)=5+144k and T^5(9d-1)=76+2187k (3x+1 shortcut map)
def T(n): return n//2 if n%2==0 else (3*n+1)//2
for k in range(200000):
    d=10+288*k
    assert T(d)==5+144*k
    x=9*d-1
    for _ in range(5): x=T(x)
    assert x==76+2187*k
print("ok 200000")
