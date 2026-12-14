def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,k):
    o=0
    for _ in range(k):
        if n%2: o+=1
        n=T(n)
    return n,o
A=126768278387294290;S=2**32*3**16;A1=11434924882485926;G0=35487004778625621588274;G1=2**39*3**23
print(S, G1, G0==279936*A+7222834, G1==279936*S)
print("T35 G0",it(G0,35), 16*A1)
x,o=it(9*G0-1,39); print("T39 9G0-1",x,o)
k=o
c0 = x-3**(k-9)*A1; print("c0",c0, "coef", 3**(k-9))
b = c0+2**14*3**(k-9); print("base", b, it(b,14), 3**12-1)
print(9*G0-1, 2**39*3**25)
