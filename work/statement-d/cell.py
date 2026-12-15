import sys, array, struct
fn=sys.argv[1]
with open(fn,'rb') as f:
    k,L,N,nE=struct.unpack('4Q',f.read(32)); H=L//2
    mu=array.array('Q'); mu.frombytes(f.read(8*H)); nu=array.array('Q'); nu.frombytes(f.read(8*H))
    p=array.array('I'); p.frombytes(f.read(4*H*H))
for a in sys.argv[2:]:
    X,Y=map(int,a.split(',')); lam=nE*mu[X-H]/N*nu[Y-H]/N
    print((X,Y),'expected',round(lam,1),'observed',p[(X-H)*H+(Y-H)])
z=[(round(nE*mu[i]/N*nu[j]/N),i+H,j+H) for i in range(H) for j in range(H) if i!=j and p[i*H+j]==0 and nE*mu[i]/N*nu[j]/N>=100]
z.sort(reverse=True); print(len(z),'empty cells with expected>=100; largest:',z[:40])
