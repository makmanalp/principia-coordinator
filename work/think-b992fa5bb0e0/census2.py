# fast one-helper census. usage: census2.py ROW J M RHO [MAXSEC]
import sys,time,collections
sys.path.insert(0,'../think-046038e8269f'); sys.path.insert(0,'.')
from price import coef_form, coef, T
from delta import step, Fr
ROW=sys.argv[1]; J=int(sys.argv[2]); M=int(sys.argv[3]); RHO=int(sys.argv[4]); MAXSEC=float(sys.argv[5]) if len(sys.argv)>5 else 3000
t0=time.time()
base={'224':(244,288),'303':(91,144),'314':(82,288)}[ROW]
P3=[3**i for i in range(80)]
# tab[state][(m,p)][gamma*2^-m mod 3^p] = bits   (m>=7)
tab={}
def build(m,k,d,p,g,bits):
    if m>=7:
        key=(g*pow(2,-m,P3[p]))%P3[p] if p else 0
        tab.setdefault((k,d),{}).setdefault((m,p),{}).setdefault(key,[]).append(g)
    if m==M: return
    build(m+1,*step(k,d,0),p,g,bits)
    build(m+1,*step(k,d,1),p+1,3*g+(1<<m),bits|(1<<m))
build(0,2,Fr(-1),0,0,0)
def itT(x,t):
    for _ in range(t): x=T(x)
    return x
found=[]; byj=collections.Counter(); closed=0.0; nodes=0
prog=open(f"prog_{ROW}_{RHO}_{J}.txt","w")
def try_close(j,r,x,k,d,o):
    st=tab.get((k,d))
    if not st: return None
    t=((RHO-r)*pow(1<<j,-1,27))%27
    B0=r+(t<<j); v0=x+P3[o]*t
    KB,ex=coef_form(j,3,B0)
    if not ex: return None
    best=None
    for (m,p),dd in st.items():
        if m>=j or p>o+3: continue
        c=o+3-p
        if c<2: continue
        for g in dd.get(v0%P3[p] if p else 0,()):
            n0=((v0<<m)-g)//P3[p]
            if n0<=0 or n0%9!=1: continue
            Kn,_=coef_form(m,c,n0)
            if not (Kn*(P3[c]<<m) <= KB*(27<<j) and Kn*n0<KB*B0): continue
            for z in (0,1):
                B=B0+(27<<j)*z; n=n0+(P3[c]<<m)*z
                assert itT(n,m)==itT(B,j) and itT(9*n-1,m)==itT(9*B-1,j),(j,r,m)
                assert coef(n)*n<coef(B)*B
            if best is None or m<best[0]: best=(m,p,n0,c,Kn)
    return best
def dfs(j,r,x,k,d,o):
    # x = T^j(r)
    global closed,nodes
    nodes+=1
    if nodes%200000==0:
        prog.write(f"{time.time()-t0:.0f}s nodes {nodes} found {len(found)} closed {closed*(1<<i0):.5f}\n"); prog.flush()
        if time.time()-t0>MAXSEC: raise SystemExit("timecap")
    if j>=8:
        b=try_close(j,r,x,k,d,o)
        if b:
            found.append((j,r,o,k,d)+b); closed+=2.0**-j; byj[j]+=1; return
    if j==J: return
    for bit in (0,1):
        xx=x+bit*P3[o]
        par=xx&1
        k2,d2=step(k,d,par)
        dfs(j+1,r|(bit<<j),T(xx),k2,d2,o+par)
r0,mod=base
i0=(mod//9).bit_length()-1
r=r0%(1<<i0)
k,d,o=2,Fr(-1),0
x=r
for t in range(i0):
    par=x&1; k,d=step(k,d,par); o+=par; x=T(x)
try: dfs(i0,r,x,k,d,o)
finally:
    out=open(f"one_{ROW}_{RHO}_{J}.txt","w")
    for t in found: out.write(' '.join(map(str,t))+'\n')
    out.close()
    s=f"row {ROW} rho {RHO} J {J} M {M} cylinders {len(found)} share {closed*(1<<i0):.6f} nodes {nodes} time {time.time()-t0:.0f}s\n{sorted(byj.items())}\n"
    # cumulative share by depth
    cum=0;line=[]
    for jj in sorted(byj): cum+=byj[jj]*2.0**-(jj-i0); line.append((jj,round(cum,5)))
    s+=str(line)+"\n"
    prog.write(s); print(s)
