import sys
sys.path.insert(0,'.')
def T(n): return n>>1 if n&1==0 else (3*n+1)>>1
W="01001111111010111111010110101110101011011100000001"; delta=21
# residue
v=0;r=0;mod=1;num=1
for ch in W:
    want=int(ch)
    if v&1!=want: r+=mod; v+=num
    v = v>>1 if v&1==0 else (3*v+1)>>1
    if want: num*=3
    mod*=2
y=r+mod*7; z=3**delta*(y+1)-1
d,c=delta,3**delta-1
for i,ch in enumerate(W):
    odd=int(ch)
    assert y&1==odd,(i,"parity")
    assert z==3**d*y+c,(i,"inv")
    if c&1==0:
        c=(3*c+1-3**d)>>1 if odd else c>>1
    elif odd:
        if d>=1: c=(c-3**(d-1))>>1; d-=1
        else: c=(1-3*c)>>1; d=1
    else:
        c=(3*c+1)>>1; d+=1
    y=T(y); z=T(z)
    print(i,odd,d,c if abs(c)<10**6 else '...', z==3**d*y+c)
