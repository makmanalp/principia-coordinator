import random
def T(x): return (3*x+1)//2 if x&1 else x//2
def Tk(x,k):
    for _ in range(k): x=T(x)
    return x
s2=1289945088
for _ in range(3000):
    t=random.randrange(2**60); 
    if _%2: t=331+2187*t
    n=1661904667+s2*t; B=196608*n+212362
    p=Tk(B,32); assert Tk(n,16)==9*p-1
    z=Tk(n,7); assert (z+1)%64==0 and ((z+1)//64)%8==7
    assert Tk(9*B-1,26)==Tk(n,10)-6
# row 18717 residual normal form: k>=3, q≡3^(k+1) mod 4 : T^{30+k+2}(9B-1)=u, T^{14+k+2}(n)=9u+2
s=107495424
c=0
while c<2000:
    t=960+6561*random.randrange(2**70); n=113994523+s*t;B=196608*n+212362;y=Tk(n,14)
    if y%2==0: continue
    k=((y+1)&-(y+1)).bit_length()-1; q=(y+1)>>k
    if q%4==pow(3,k+1,4):
        u=Tk(9*B-1,32+k); assert u==(3**(k-1)*q-1)//4 and Tk(n,16+k)==9*u+2; c+=1
print('ok')
