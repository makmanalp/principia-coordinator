# Monte Carlo of the pair walk (k,c): y = 3^k x + c, one fair bit of x per shortcut step.
# Estimates sqrt(t)*P(not absorbed by t), to compare with Leen's law (2/sqrt(pi))*(s + E_{s,D} M).
import random, math, sys
P3=[3**i for i in range(4000)]
def step(k,c,b):
    if c%2==0:
        return (k,c//2) if b==0 else (k,(3*c+1-P3[k])//2)
    if b==0: return (k+1,(3*c+1)//2)
    if k>=1: return (k-1,(c-P3[k-1])//2)
    return (1,(1-3*c)//2)
def validate(n=300,steps=200):
    T=lambda v:(v//2 if v%2==0 else (3*v+1)//2)
    for _ in range(n):
        k=random.randint(0,4); c=random.randint(-50,50); x=random.getrandbits(steps+40)
        y=P3[k]*x+c; xx=x
        for i in range(steps):
            b=xx&1
            # orientation swap at k=0, c odd, x odd: roles swap
            swap = (c%2!=0 and b==1 and k==0)
            k,c=step(k,c,b)
            xx,y=T(xx),T(y)
            if swap: xx,y=y,xx
            assert y==P3[k]*xx+c,(k,c)
    print('validate ok')
def run(k0,c0,N,T,marks,seed):
    random.seed(seed); surv=[0]*len(marks)
    for _ in range(N):
        k,c=k0,c0; t=0; alive=True
        bits=random.getrandbits(T)
        for mi,m in enumerate(marks):
            while t<m:
                if k==0 and c==0: alive=False; break
                k,c=step(k,c,(bits>>t)&1); t+=1
            if not alive or (k==0 and c==0): break
            surv[mi]+=1
    return surv
validate()
N=int(sys.argv[1]); marks=[256,1024,4096]
for (k0,c0) in [(0,1),(2,-1),(2,-16),(1,4),(3,-26),(0,2),(0,3),(1,2)]:
    s=run(k0,c0,N,marks[-1],marks,12345)
    out=[]
    for m,v in zip(marks,s):
        p=v/N; coef=p*math.sqrt(m); cap=coef*math.sqrt(math.pi)/2
        out.append('t=%d P=%.4f sqrt(t)P=%.2f cap=%.2f(+-%.2f)'%(m,p,coef,cap,math.sqrt(p*(1-p)/N)*math.sqrt(m)*math.sqrt(math.pi)/2))
    print((k0,c0),' | '.join(out),flush=True)
