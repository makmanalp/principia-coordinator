import sys,time
S=666927; K=914570
B=(2**S-K)//3**9
y=9*B-1
def T(n): return n//2 if n%2==0 else (3*n+1)//2
# table for 16-step chunks
N=16
tab=[]
for r in range(1<<N):
    x=r;o=0
    for _ in range(N):
        if x&1: x=(3*x+1)>>1;o+=1
        else: x>>=1
    tab.append((x,o))
P3=[3**i for i in range(N+1)]
def reach(x):
    t=0;odd=0;mx=x.bit_length()
    while x>=(1<<N)*4:
        a,o=tab[x&0xFFFF]; x=a+P3[o]*(x>>N); t+=N; odd+=o
    while x!=1:
        if x&1: odd+=1
        x=T(x);t+=1
    return t,odd,mx
t0=time.time()
print("B bits",B.bit_length(),"B steps",reach(B)[:2])
print("y steps",reach(y)[:2], time.time()-t0)
