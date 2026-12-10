import sys; sys.path.insert(0,'.')
from cov import *
from tree import lowcert
N=S0-8*S1
x=N;orb=[]
for i in range(60):
    orb.append(x); x=T(x)
print("N",N,orb[:45])
# siblings off the ray t=-8
for d in range(2,46):
    a=(-8)%(2**d)+2**d   # t ≡ -8+2^d mod 2^(d+1)
    D=2**(d+1)
    found=None
    # explore subtree up to +3
    stack=[(a,D)]
    res=[]
    while stack:
        a1,D1=stack.pop()
        if dead(a1,D1) is not None: res.append((v(2,D1),'dead')); continue
        r=lowcert(a1,D1,34)
        if r: res.append((v(2,D1),(a1-(-8)%D1)//2**d if True else 0,r[0],r[1],"L=2^%d*3^%d"%(v(2,r[3]),v(3,r[3])), "x/n=%.4f"%(r[3]/(S1*D1)))); continue
        if v(2,D1)<d+4: stack+=[(a1,2*D1),(a1+D1,2*D1)]
        else: res.append((v(2,D1),'open'))
    print(d,sorted(res,key=str))
