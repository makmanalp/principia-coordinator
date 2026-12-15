import sys, array, struct
fn=sys.argv[1]
with open(fn,'rb') as f:
    k,L,N,nE=struct.unpack('4Q',f.read(32)); H=L//2
    mu=array.array('Q'); mu.frombytes(f.read(8*H)); nu=array.array('Q'); nu.frombytes(f.read(8*H))
    p=array.array('I'); p.frombytes(f.read(4*H*H))
top=sorted(range(H),key=lambda i:-mu[i])[:12]
print("top mu:",[(i+H,round(mu[i]/N,4)) for i in top])
topn=sorted(range(H),key=lambda i:-nu[i])[:12]
print("top nu:",[(i+H,round(nu[i]/N,4)) for i in topn])
print("support sizes:",sum(1 for i in range(H) if mu[i]),sum(1 for i in range(H) if nu[i]))
rows=[]
for i in range(H):
    for j in range(H):
        lam=nE*mu[i]/N*nu[j]/N
        if lam>=200 and i!=j: rows.append((p[i*H+j]/lam,i+H,j+H,round(lam,1),p[i*H+j]))
rows.sort()
for r in rows[:25]: print(r)
print('...')
for r in rows[-8:]: print(r)
