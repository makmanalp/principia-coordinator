"""Check the merger equation beta(V')-beta(V) = (1+e)*3^i + 3^i' , i-i' = n+5, on all merging classes found by brute force."""
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def vec(x,j):
    i=0;beta=0;pos=[]
    for p in range(j):
        if x&1: beta=3*beta+2**p; i+=1; x=(3*x+1)//2
        else: x//=2
    return x,i,beta
tot=0
for n,e,j in [(0,0,14),(0,1,14),(1,0,17),(1,1,16),(2,0,18),(2,1,18),(0,0,18),(0,1,17)]:
    found=[]
    for w in range(1,2**j,2):
        big=w+2**j*(3**40)   # same class, large member
        res=[]
        for ww in (big,big+2**(j+3)):
            if e==0: X=3**n*ww+1; Y=3**(5+2*n)*ww-1
            else: X=3**(n+1)*ww+2; Y=3**(6+2*n)*ww-1
            xj,i,b=vec(X,j); yj,i2,b2=vec(Y,j)
            res.append((xj==yj,i,i2,b,b2))
        if res[0][0] and res[1][0]:
            _,i,i2,b,b2=res[0]
            assert i-i2==n+5 and b2-b==(1+e)*3**i+3**i2,(n,e,w)
            found.append(w)
        else:
            _,i,i2,b,b2=res[0]
            assert not (i-i2==n+5 and b2-b==(1+e)*3**i+3**i2)
    tot+=len(found)
    print('n',n,'e',e,'clock',j,'merging classes w mod 2^%d:'%j,len(found),'mass',len(found)/2**(j-1),'examples',found[:3])
print('equation holds iff merged on all classes tested; total merging classes',tot)
