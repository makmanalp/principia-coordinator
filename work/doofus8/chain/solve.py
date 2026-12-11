import sys,json,io,contextlib,itertools,math,random,os
sys.argv_keep=sys.argv[:]; sys.argv=['x','16']
with contextlib.redirect_stdout(io.StringIO()):
    exec(open('phase.py').read().split("if __name__")[0])
sys.argv=sys.argv_keep
LG=math.log2(3); W=int(os.environ.get('W','170')); SS=list(range(-W,W+1)); INF=10**9
def v(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e
U=lambda x:9*x-1
# one representative anchor per shift value: smallest total clock
rep={}
for d,lst in pool.items():
    best=None
    for g,t in lst:
        c=G[g][0]+G[g][1]*t; k=no(c)[0]+no(U(c))[0]
        if best is None or k<best[0]: best=(k,g,t,c)
    rep[d]=best[1:]
def dp(B0,gs,beta,cap):
    """gs: list of (eps,g,c). returns (alpha, s-list) minimizing alpha for given beta, helper log-ratio<=cap"""
    nodes=[B0]
    for eps,g,c in gs: nodes+= [c,U(c)] if eps>0 else [U(c),c]
    nodes.append(U(B0))
    N=[no(x) for x in nodes]
    xs=[0,2,4,6]; ys=[1,3,5,7]
    a=[0]; b=[0]
    for j in range(4):
        nx,ox=N[xs[j]]; ny,oy=N[ys[j]]
        a.append(a[-1]+ny-nx); b.append(b[-1]+ox-oy+(2*gs[j-1][0] if j>0 else 0))
    # b[j] as defined: Bt(y_j)=b_j+s_j where b_j includes gate terms of gates <j
    s4=2-b[4]
    if a[4]!=2*s4: return None
    n=len(SS); f=[INF]*n; f[W]=-INF
    back=[]
    for j in range(1,5):
        nx=N[xs[j-1]][0]; const=nx-1-a[j-1]
        # prefix min of f (arg), suffix min of max(f(sp),const+2sp)
        pm=[0]*n; bi=0
        for i in range(n):
            if f[i]<f[bi]: bi=i
            pm[i]=bi
        sm=[0]*n; bi=n-1; h=[max(f[i],const+2*SS[i]) for i in range(n)]
        for i in range(n-1,-1,-1):
            if h[i]<h[bi]: bi=i
            sm[i]=bi
        nf=[INF]*n; arg=[0]*n
        if j<4:
            eps,g,c=gs[j-1]; ag,bg=v(G[g][1],2),v(G[g][1],3)
        for i in range(n):
            sn=SS[i]
            if j<4:
                AC=a[j]-2*sn; BC=b[j]+sn-(0 if eps>0 else 2)
                if not (beta+BC>=bg and AC+LG*BC<=cap): continue
                node=ag-AC
            else:
                if sn!=s4: continue
                node=-INF
            c1=max(f[pm[i]],const+2*sn); k=pm[i]
            if i+1<n and h[sm[i+1]]<c1: c1=h[sm[i+1]]; k=sm[i+1]
            nf[i]=max(c1,node); arg[i]=k
        f=nf; back.append(arg)
    i=(s4+W) if -W<=s4<=W else None
    if i is None or f[i]>=INF: return None
    alpha=max(int(f[i]),0); path=[s4]
    for j in range(3,-1,-1):
        i=back[j][i]; path.append(int(SS[i]))
    return alpha,path[::-1],nodes,N,a,b
if __name__=='__main__':
    B0=int(sys.argv[1]); cap=float(sys.argv[2]); betas=list(map(int,sys.argv[3].split(',')))
    Dv=D(B0); print('B0',B0,'D',Dv,'in S1',Dv in S1,'S2',Dv in S2,'S3',Dv in S3,flush=True)
    sh=[(e,d) for d in rep for e in (1,-1)]
    best={}
    for (e1,d1),(e2,d2) in itertools.product(sh,sh):
        r=Dv-e1*d1-e2*d2
        for e3 in (1,-1):
            d3=e3*r
            if d3 not in rep: continue
            if os.environ.get('DISTINCT') and len({d1,d2,d3})<3: continue
            gs=[(e,rep[d][0],rep[d][2]) for e,d in ((e1,d1),(e2,d2),(e3,d3))]
            for beta in betas:
                res=dp(B0,gs,beta,cap)
                if res and (beta not in best or res[0]<best[beta][0]):
                    best[beta]=(res[0],[(e,rep[d][0],rep[d][1],d) for e,d in ((e1,d1),(e2,d2),(e3,d3))],res[1])
    for beta in betas: print('beta',beta,best.get(beta),flush=True)
    json.dump(best,open('best_%d_%s.json'%(B0,sys.argv[2]),'w'))
