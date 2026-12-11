import sys
def forced(A,v,p):
    for i in range(v):
        if A%2==0: A//=2
        else: A=(3*A+1)//2; p+=1
    return A,p
def state(A1,v1,p1,A2,v2,p2):
    a,pa=forced(A1,v1,p1); b,pb=forced(A2,v2,p2)
    return (pb-pa, b-3**(pb-pa)*a) if pa<=pb else (pa-pb, a-3**(pa-pb)*b)
def step(k,c,bit):
    if c%2==0: return (k,c//2) if bit==0 else (k,(3*c+1-3**k)//2)
    if bit==0: return (k+1,(3*c+1)//2)
    if k>=1: return (k-1,(c-3**(k-1))//2)
    return (1,(1-3*c)//2)
def dp(k0,c0,N):
    cur={(k0,c0):1}; newc=[]; 
    for n in range(1,N+1):
        nxt={}; new=0
        for (k,c),w in cur.items():
            for bit in (0,1):
                s=step(k,c,bit)
                if s==(0,0): new+=w
                else: nxt[s]=nxt.get(s,0)+w
        cur=nxt; newc.append(new)
    return newc
N=int(sys.argv[1])
for kk in range(43,51):
    A=82+288*(2**kk-1)   # u=1 representative; h=2^k u -1 = (2^k-1)+2^k (u-1)
    st=state(A,kk+5,2,9*A-1,kk+5,4)
    nc=dp(st[0],st[1],N)
    tot=sum(c*2**(N-1-i) for i,c in enumerate(nc))
    first=next((i+1 for i,c in enumerate(nc) if c),None)
    print("shell k=%d direct state k=%d c=%d | prefix-code sum through %d bits of u = %d/2^%d = %.6f | first class at depth %s | classes by depth %s"%(kk,st[0],st[1],N,tot,N,tot/2**N,first,nc[:14]))
