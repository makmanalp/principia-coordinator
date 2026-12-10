# exact check of the B=154 example and of the generic first four steps
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def seg(x,M):
    o=[x]
    while o[-1]<=M and len(o)<10**6:
        if o[-1]==1: break
        o.append(T(o[-1]))
    return o
B=154; M=B*B
a=seg(B,M); b=seg(9*B-1,M)
print(a[:8], a.index(29), b.index(29), max(a), max(b), M)
for t in range(1000):
    B=10+144*t; x=B
    for _ in range(4): x=T(x)
    assert x==2+27*t and 16*x==3*B+2
print("B=10+144t -> 2+27t in 4 steps ok")
