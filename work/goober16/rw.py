# enumerate gated return words. usage: enum.py F SM out
# cell: helper c (comp-five, LowDonors gate), T^n(c)=y=T^5(B)=71+243h, T^n(9c-1)=9y-16=T^5(9B-1), equal odd counts O.
# automaton: u=T^j(c), v=T^j(9c-1)=3^(2+e)u-delta ; delta stored as delta*3^K
import sys,time
sys.setrecursionlimit(10000)
sys.path.insert(0,"<repo>/work/goober16"); from gates import gates,prefix
DM=int(sys.argv[1]); F=DM-6; SM=int(sys.argv[2]); out=open(sys.argv[3],'w')
t0=time.time()
K=70; ONE=3**K; P3={i:3**(K+i) for i in range(-60,60)}; T16=16*ONE
def step(e,d,ub):
    al=P3[2+e]
    if d&1==0:
        return (e,d>>1) if ub==0 else (e,(3*d+al-ONE)>>1)
    else:
        return (e+1,(3*d-ONE)>>1) if ub==0 else (e-1,(d+al//3)>>1)
G=gates(); S20=6010930%2**20
Lf=[{}]
for (X,C2,Z,C3) in G:
    e,d,ou,k=prefix(X,C2); d=int(d*ONE)
    if max(e,0)<=F: Lf[0][(e,d)]=0
for j in range(SM):
    nxt={}
    for (e,d),ou in Lf[j].items():
        for ub in (0,1):
            e2,d2=step(e,d,ub); o2=ou+ub
            if o2+max(e2,0)>F: continue
            if o2<nxt.get((e2,d2),99): nxt[(e2,d2)]=o2
    Lf.append(nxt)
    if j%5==0: print('fwd',j,len(nxt),'t %.0f'%(time.time()-t0),flush=True)
    if not nxt: break
SM=len(Lf)-1
need=[None]*(SM+1)
need[SM]={k:0 for k in Lf[SM] if k==(0,T16)}
for j in range(SM-1,-1,-1):
    nd={}; nx=need[j+1]
    for (e,d) in Lf[j]:
        m=0 if (e,d)==(0,T16) else 99
        for ub in (0,1):
            t=nx.get(step(e,d,ub))
            if t is not None and t+ub<m: m=t+ub
        if m<99: nd[(e,d)]=m
    need[j]=nd
del Lf
print('need sizes',[len(x) for x in need],'t %.0f'%(time.time()-t0),flush=True)
ncell=0; nword=0; skipped=0
def dfs(e,d,ou,k,j):
    global nword
    if e==0 and d==T16 and j>X:
        nword+=1; emit(j,OU0+ou,k)
    if j>=X+SM: return
    nx=need[j-X+1]
    for ub in (0,1):
        st=step(e,d,ub)
        t=nx.get(st)
        if t is None or ou+ub+t>FG: continue
        dfs(st[0],st[1],ou+ub,(3*k+(1<<j)) if ub else k,j+1)
def emit(n,O,k):
    global ncell,skipped
    # c=(2^n y-k)/3^O ; c = c3 mod 3^z  <=> y = (k+3^O c3)/2^n mod 3^(O+z)
    M=3**(O+Z)
    y=(k+3**O*C3)*pow(2,-n,M)%M
    if (y-71)%243: return
    rho=(y-71)//243; Dp=O+Z-5
    r=(-k*pow(3,-O,1<<n))%(1<<n)   # c mod 2^n
    assert r%(1<<X)==C2
    if n<20: skipped+=1; return
    if r%(1<<20)==S20: return
    c0=((1<<n)*(71+243*rho)-k)//3**O; B0=82+288*rho
    assert ((1<<n)*(71+243*rho)-k)%3**O==0 and c0%2304==2098 and c0%2**X==C2 and c0%3**Z==C3
    caps=[int((1<<n)*243<=(1<<cap)*288*3**O and c0<(1<<cap)*B0) for cap in (0,30,65)]
    ncell+=1
    out.write('%d %d %d %d %d %d %d %d %d\n'%(Dp,rho,n,O,caps[0],caps[1],caps[2],GI,c0))
for GI,((X,C2,Z,C3),nm) in enumerate(sorted(G.items())):
    e,d,OU0,k=prefix(X,C2); d=int(d*ONE)
    FG=DM+5-OU0-Z
    if (e,d) in need[0] and need[0][(e,d)]<=FG: dfs(e,d,0,k,X)
    if GI%100==0: print('gate',GI,'words',nword,'cells',ncell,'t %.0f'%(time.time()-t0),flush=True)
print('DONE words',nword,'cells',ncell,'skipped n<20',skipped,'t %.0f'%(time.time()-t0),flush=True)
