# T1: state complexity of the pair walk from the H1 start state; loops (pumpable words).
# state (k,c): y = 3^k x + c ; x = u = 71+243h (h even => first bit 1), y = 9u-16.
import sys, random
def step(k,c,b):
    if c%2==0:
        return (k,c//2) if b==0 else (k,(3*c+1-3**k)//2)
    if b==0: return (k+1,(3*c+1)//2)
    if k>=1: return (k-1,(c-3**(k-1))//2)
    return (1,(1-3*c)//2)
def T(n): return n//2 if n%2==0 else (3*n+1)//2
# validate against integers
random.seed(1)
for _ in range(2000):
    x=random.randrange(1,1<<60); k=random.randrange(0,5); c=random.randrange(-500,500)
    y=3**k*x+c; xx,yy,kk,cc=x,y,k,c
    for i in range(80):
        b=xx%2; k2,c2=step(kk,cc,b)
        swap = (cc%2==1 and b==1 and kk==0)
        xn,yn=T(xx),T(yy)
        if swap: xn,yn=yn,xn
        assert yn==3**k2*xn+c2
        xx,yy,kk,cc=xn,yn,k2,c2
print("walk validated")
N=int(sys.argv[1]) if len(sys.argv)>1 else 30
cur={(2,-28):1}  # after forced first bit 1 from (2,-16)
tot=1; merged=0
seen={(2,-16):0,(2,-28):1}; revisits=0
print("n states surv_frac new_states max_k distinct_c_at_k<=2")
for n in range(2,N+1):
    nxt={}
    for (k,c),m in cur.items():
        for b in (0,1):
            s=step(k,c,b)
            if s==(0,0): continue
            nxt[s]=nxt.get(s,0)+m
    new=0
    for s in nxt:
        if s not in seen: seen[s]=n; new+=1
    cur=nxt
    surv=sum(cur.values())/2**(n-1)
    print(n,len(cur),round(surv,4),new,max(k for k,c in cur),sum(1 for k,c in cur if k<=2),flush=True)
    if len(cur)>3_000_000: break
