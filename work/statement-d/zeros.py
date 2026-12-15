import sys, array, struct
fn=sys.argv[1]
with open(fn,'rb') as f:
    k,L,N,nE=struct.unpack('4Q',f.read(32)); H=L//2
    mu=array.array('Q'); mu.frombytes(f.read(8*H)); nu=array.array('Q'); nu.frombytes(f.read(8*H))
    p=array.array('I'); p.frombytes(f.read(4*H*H))
def orb(n):
    o=[n]
    while n!=1:
        n=n//2 if n%2==0 else (3*n+1)//2; o.append(n)
    o.append(2); return o
def merge(X,Y):
    ox=orb(X); oy=orb(Y); sy={v:i for i,v in reversed(list(enumerate(oy)))}
    for i,v in enumerate(ox):
        if v in sy:
            j=sy[v]; return v,i,sum(z%2 for z in ox[:i]),j,sum(z%2 for z in oy[:j])
from collections import defaultdict
st=defaultdict(lambda:[0,0,0.0,0.0])
for i in range(H):
    for j in range(H):
        lam=nE*mu[i]/N*nu[j]/N
        if lam>=50 and i!=j:
            v,sx,ax,sy,ay=merge(i+H,j+H)
            key=(sx-sy, ax-ay)   # lag and odd-count difference from passage values to the first common value
            e=st[key]; e[0]+=1; e[1]+= (p[i*H+j]==0); e[2]+=lam; e[3]+=p[i*H+j]
print("k",k,"L",L)
print("(lag sX-sY, odd diff aX-aY): cells, zero cells, expected, observed, ratio")
for key in sorted(st):
    e=st[key]
    print(key, e[0], e[1], round(e[2]), e[3], round(e[3]/e[2],3))
