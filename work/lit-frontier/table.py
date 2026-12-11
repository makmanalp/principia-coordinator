import random, math
P3=[3**i for i in range(3000)]
def step(k,c,b):
    if c%2==0:
        return (k,c//2) if b==0 else (k,(3*c+1-P3[k])//2)
    if b==0: return (k+1,(3*c+1)//2)
    if k>=1: return (k-1,(c-P3[k-1])//2)
    return (1,(1-3*c)//2)
N=2500;T=512
res={}
for k0 in range(4):
    for c0 in range(-6,7):
        if (k0,c0)==(0,0): continue
        random.seed(777); s=0
        for _ in range(N):
            k,c=k0,c0; bits=random.getrandbits(T)
            for t in range(T):
                if k==0 and c==0: break
                k,c=step(k,c,(bits>>t)&1)
            else:
                if not (k==0 and c==0): s+=1
        res[(k0,c0)]=s/N
base=res[(0,1)]
for k0 in range(4):
    print('k=%d:'%k0,' '.join('%+d:%.2f'%(c0,res[(k0,c0)]/base) for c0 in range(-6,7) if (k0,c0) in res),flush=True)
print('base P(0,1) at 512 =',base)
