import random
random.seed(180)
def comps(L,T):
    par=list(range(L+1))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for n in range(1,L+1):
        m=T(n)
        if 1<=m<=L: par[f(n)]=f(m)
    return [f(n) for n in range(L+1)]
def rank(M,p):
    M=[r[:] for r in M]; rk=0; rows=len(M); cols=len(M[0])
    for c in range(cols):
        piv=next((i for i in range(rk,rows) if M[i][c]%p),None)
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]; inv=pow(M[rk][c],p-2,p)
        M[rk]=[x*inv%p for x in M[rk]]
        for i in range(rows):
            if i!=rk and M[i][c]%p:
                k=M[i][c]; M[i]=[(a-k*b)%p for a,b in zip(M[i],M[rk])]
        rk+=1
    return rk
T3=lambda n: n//2 if n%2==0 else (3*n+1)//2
T5=lambda n: n//2 if n%2==0 else (5*n+1)//2
def run(X,L,T,p,trials,N=None,name=''):
    N=N or X//32; c=comps(L,T); roots=sorted(set(c[1:]))
    viol=0; dep=0; nonconst_full=0
    for t in range(trials):
        k=random.choice([2,2,3,len(roots)])   # few colours, or all independent
        col={r:random.randrange(p) if k==len(roots) else random.randrange(min(k,p)) for r in roots}
        if t==0: col={r:1 for r in roots}
        f=[0]+[col[c[n]] for n in range(1,L+1)]
        const=len(set(f[1:2*X+1]))==1
        H=[[f[n+j] if n+j<=L else 0 for j in range(N)] for n in range(X,2*X)]
        r=rank(H,p)
        if (r<N)!=const: viol+=1; w=(t,r,const)
        dep+= r<N
    print(name,'X',X,'L',L,'p',p,'N',N,'components',len(roots),'trials',trials,'dependent',dep,'violations of (rank<N iff const on [1,2X])',viol)
for p in (2,3,7): run(512,1536,T3,p,300,name='3x+1')
run(512,4096,T3,2,200,name='3x+1')
run(640,1920,T3,5,200,name='3x+1')
run(512,1536,T5,2,300,name='5x+1 control')
