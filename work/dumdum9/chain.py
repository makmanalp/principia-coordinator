# Exact chain for two affine arms y = 3^k x + c (x free 2-adic), shortcut map T.
import random, sys
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def step(k,c,bit):
    # bit = parity of x
    if c%2==0:
        if bit==0: return (k,c//2)
        return (k,(3*c+1-3**k)//2)
    if bit==0: return (k+1,(3*c+1)//2)
    if k>=1: return (k-1,(c-3**(k-1))//2)
    return (1,(1-3*c)//2)
def validate(trials=2000,n=300):
    # compare chain against direct iteration with random x
    for _ in range(trials):
        k=random.randint(0,4); c=random.randint(-50,50)
        x=random.getrandbits(n+200)+ (1<<(n+210)); y=3**k*x+c
        a,b=x,y; kk,cc=k,c; sw=False
        for t in range(n):
            bit=a%2
            if kk==0 and cc%2==1 and bit==1:
                # swap orientation
                a2,b2=T(a),T(b); a,b=b2,a2
            else:
                a,b=T(a),T(b)
            kk,cc=step(kk,cc,bit)
            assert b==3**kk*a+cc,(k,c,t)
            assert ((kk,cc)==(0,0))==(a==b)
    print("validate ok")
def dp(k0,c0,N,cap=3000000):
    # exact: weights are integers over 2^n; absorbed mass tracked exactly
    cur={(k0,c0):1}; absorbed=0  # absorbed numerator over 2^n
    out=[]
    for n in range(1,N+1):
        nxt={}; absorbed*=2
        for (k,c),w in cur.items():
            for bit in (0,1):
                s=step(k,c,bit)
                if s==(0,0): absorbed+=w
                else: nxt[s]=nxt.get(s,0)+w
        cur=nxt
        out.append((n,absorbed,len(cur)))
        print(n,absorbed,"/2^%d"%n,"%.6f"%(absorbed/2**n),len(cur),flush=True)
        if len(cur)>cap: break
    return out
if __name__=="__main__":
    if sys.argv[1]=="validate": validate()
    else: dp(int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
