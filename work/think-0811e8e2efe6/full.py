# All-depth first moment of upper-endpoint gates in B's ordinary component on the 9013 cylinder
# (X = 2^(J+1) = X0 mod 3^14), unfunded and row-0-funded.  Usage: full.py <log2 C2> <JMAX>
# Vertices: v = (2^x 3^u X + G)/3^b (b=0 or u=0), reached by fixed words: T^N(v) = T^M(B) as affine forms.
import sys, math, bisect, itertools
from fractions import Fraction as F
from collections import defaultdict
sys.setrecursionlimit(10000)
X0=3378688; M14=3**14; L3=math.log2(3)
LC=int(sys.argv[1]); JMAX=int(sys.argv[2]); L1296=math.log2(1296)
GM=int(1.5*2**LC)
# --- 1. integer germs: memo g -> (N,O,lmin) to first hit of -17 ; None if other basin
memo={-17:(0,0,0.0),-1:None,-5:None,-7:None,-10:None}
def T(g): return g//2 if g%2==0 else (3*g+1)//2
def info(g):
    path=[]
    while g not in memo:
        path.append(g); g=T(g)
    r=memo[g]
    for h in reversed(path):
        if r is not None:
            N,O,lm=r; odd=h&1
            r=(N+1,O+odd,(L3-1 if odd else -1.0)+min(0.0,lm))
        memo[h]=r
    return r
inv3=pow(3,-1,16)
def gate_measure(x,u,b,G):
    k=b+4; m=3**k
    rhs=(8*3**b-G)%m
    if u>=k: return F(1) if rhs==0 else F(0)
    if rhs%3**u: return F(0)
    kk=k-u; mm=3**kk
    rho=(rhs//3**u)*pow(2,-x,mm)%mm
    if kk<=14: return F(1) if X0%mm==rho else F(0)
    return F(1,3**(kk-14)) if rho%M14==X0 else F(0)
detunf=defaultdict(F); det=defaultdict(F); exs=[]
def gate_check(x,u,b,G,ls,lm):
    if ls>=L1296-1e-9: return
    if (G*pow(inv3,b,16))%16!=9: return
    g=gate_measure(x,u,b,G)
    if g==0: return
    detunf[b]+=g
    d=lm-(ls+2-2*L3)
    assert abs(d)>1e-9
    if d>0: det[b]+=g; exs.append((x,u,b,G,round(2**ls,2),g))
roots=[]; maxratio=0; nb=0
for g in range(-2,-GM-1,-1):
    r=info(g)
    if r is None: continue
    nb+=1
    N,O,lm=r
    k0=-((9-O)//7)   # smallest integer k with 9+7k-O>=0 (k=-1 allowed: one lap before B reaches -17)
    k=k0
    while True:
        x=N-10-11*k; u=9+7*k-O; ls=x+u*L3
        if ls>LC: break
        if k==k0: maxratio=max(maxratio,-g/2**ls)
        if u==0: roots.append((x,g,ls,ls+lm))
        elif ls<L1296: gate_check(x,u,0,g,ls,ls+lm)
        k+=1
print('germs in -17 basin with |g|<=%d: %d ; roots (u=0, slope 2^x<=2^%d): %d ; max |g|/slope(g,kmin)=%.3f'%(GM,nb,LC,len(roots),maxratio))
# --- 2. paid deterministic tree, depths 1..14 (X-depth of point), slope cap 2^LC
front=[]; frontx=[]; cnt=defaultdict(int)
p3=[3**i for i in range(20)]
stack=[]
for (x,g,ls,lm) in roots:
    gate_check(x,0,0,g,ls,lm)
    stack.append((x,0,g,ls,lm,True))
while stack:
    x,b,G,ls,lm,isroot=stack.pop()
    cm=min(ls,lm)
    # I child
    if b<14:
        G2=2*G-p3[b]; m=p3[b+1]
        if (pow(2,x+1,m)*X0+G2)%m==0:
            ls2=ls+1-L3
            cnt[b+1]+=1
            gate_check(x+1,0,b+1,G2,ls2,cm)
            if b+1==14: front.append((x+1,(G2*pow(inv3,14,16))%16,ls2,cm)); frontx.append((x+1,G2,ls2,cm))
            stack.append((x+1,b+1,G2,ls2,cm,False))
    if not isroot and ls+1<=LC:
        cnt[b]+=1
        gate_check(x+1,0,b,2*G,ls+1,cm)
        if b==14: front.append((x+1,(2*G*pow(inv3,14,16))%16,ls+1,cm)); frontx.append((x+1,2*G,ls+1,cm))
        stack.append((x+1,b,2*G,ls+1,cm,False))
print('paid vertices by depth',sorted(cnt.items()))
print('deterministic gates (point depth<=14): unfunded',{b:str(v) for b,v in sorted(detunf.items())},' row0-funded',{b:str(v) for b,v in sorted(det.items())})
for e in exs[:10]: print('   funded ex (x,u,b,G,slope,measure)',e)
print('frontier',len(front))
# --- 3. paid random part: backward words from frontier, first letter I
def bk(g,l): return (2*g)%16 if l=='D' else ((2*g-1)*inv3)%16
pats=[]
for p in range(16):
    w=[('D','I')[(p>>i)&1] for i in range(4)]
    g=0
    for l in w: g=bk(g,l)
    if g==9: pats.append(w)
NMAX=int(1.59*JMAX)+14
def ok(n,i,barrier): return (not barrier) or 9*3**i>=4*2**n
def table(barrier):
    cur=defaultdict(int)
    for w in pats:
        n=i=0; good=True
        for l in reversed(w):
            n+=1; i+=(l=='I')
            if not ok(n,i,barrier): good=False;break
        if good: cur[i]+=1
    T=[dict() for _ in range(JMAX+1)]
    n=4
    while n<NMAX:
        nxt=defaultdict(int)
        for i,c in cur.items():
            if ok(n+1,i,barrier): nxt[i]+=c
            if i+1<=JMAX and ok(n+1,i+1,barrier):
                nxt[i+1]+=c
                T[i+1][n+1]=T[i+1].get(n+1,0)+c
        cur=nxt; n+=1
    return T
# group frontier
grp=defaultdict(int)
for (x,g16,ls,lm) in front:
    dR=min(0.0,lm-ls)
    grp[(x,g16,round(dR,9))]+=1
print('frontier groups',len(grp))
res={}
for barrier in (True,False):
    Tb=table(barrier); cum=[]
    for j in range(JMAX+1):
        ns=sorted(Tb[j]); acc=0; cs=[]
        for n in ns: acc+=Tb[j][n]; cs.append(acc)
        cum.append((ns,cs))
    out=defaultdict(F)
    for (x,g0,dR),mult in grp.items():
        ls=x-14*L3
        for n in range(1,5):
            for w in itertools.product('DI',repeat=n):
                if w[0]!='I': continue
                g=g0
                for l in w: g=bk(g,l)
                if g!=9: continue
                j=w.count('I'); lsy=ls+n-j*L3
                if lsy>=L1296: continue
                if barrier:
                    nn=ii=0; good=True
                    for l in reversed(w):
                        nn+=1; ii+=(l=='I')
                        if 9*3**ii<4*2**nn: good=False;break
                    if not good or ls+dR<lsy+2-2*L3: continue
                out[j]+=F(mult,3**(j+4))
        for j in range(1,JMAX+1):
            ns,cs=cum[j]
            if not ns: continue
            lim=1296*3**(14+j)
            nmax=lim.bit_length()-1-x
            if 2**(x+nmax)>=lim: nmax-=1
            if barrier and dR<0:
                v=2*L3-2+j*L3+dR
                assert abs(v-round(v))>1e-9
                nmax=min(nmax,math.floor(v))
            idx=bisect.bisect_right(ns,nmax)
            if idx: out[j]+=F(mult*cs[idx-1],3**(j+4))
    res[barrier]=out
for barrier in (True,False):
    out=res[barrier]; d=(det if barrier else detunf)
    base=sum(d.values()); acc=base
    print('ROW0-FUNDED' if barrier else 'UNFUNDED','upper gates: first moment; deterministic part =',float(base))
    for j in range(1,JMAX+1):
        acc+=out[j]
        if j<=8 or j in (10,12,16,20,26,30,40,50,60,80,100,150,200,250,300) or j==JMAX: print('  X-depth<=%d: term %.4e cum %.6e'%(14+j,float(out[j]),float(acc)), ' term*3^10=%s'%str(out[j]*3**10) if j<=6 else '')

# --- 4. lower-endpoint gates (c itself in B's component): c = 1 mod 9, germ = 10 mod 16, slope < 144. Unfunded first moment.
L144=math.log2(144)
def lower_measure(x,u,b,G):
    k=b+2; m=3**k
    rhs=(3**b-G)%m
    if u>=k: return F(1) if rhs==0 else F(0)
    if rhs%3**u: return F(0)
    kk=k-u; mm=3**kk
    rho=(rhs//3**u)*pow(2,-x,mm)%mm
    if kk<=14: return F(1) if X0%mm==rho else F(0)
    return F(1,3**(kk-14)) if rho%M14==X0 else F(0)
lowdet=defaultdict(F)
def low_check(x,u,b,G,ls):
    if ls>=L144-1e-9 or (G*pow(inv3,b,16))%16!=10: return
    g=lower_measure(x,u,b,G)
    if g:
        lowdet[b]+=g
        if b<=14: print("   deterministic lower gate (x,u,b,G):",x,u,b,G,"slope %.4f"%2**ls,"measure",g)
for g in range(-2,-GM-1,-1):
    r=memo.get(g)
    if r is None: continue
    N,O,lm=r; k=-((9-O)//7)
    while True:
        x=N-10-11*k; u=9+7*k-O; ls=x+u*L3
        if ls>=L144: break
        low_check(x,u,0,g,ls); k+=1
stack=[(x,0,g,ls,True) for (x,g,ls,lm) in roots]
while stack:
    x,b,G,ls,isroot=stack.pop()
    if b<14:
        G2=2*G-p3[b]; m=p3[b+1]
        if (pow(2,x+1,m)*X0+G2)%m==0:
            low_check(x+1,0,b+1,G2,ls+1-L3); stack.append((x+1,b+1,G2,ls+1-L3,False))
    if not isroot and ls+1<=LC:
        low_check(x+1,0,b,2*G,ls+1); stack.append((x+1,b,2*G,ls+1,False))
pl=[]
for p in range(16):
    w=[('D','I')[(p>>i)&1] for i in range(4)]
    g=0
    for l in w: g=bk(g,l)
    if g==10: pl.append(w)
# unbarriered words from frontier, first letter I, last four letters in pl: count = sum over patterns of C(n-5, j-1-i(p)) (n>=5)
outl=defaultdict(F)
cache={}
def cumcount(j,nmax):
    key=(j,nmax)
    if key not in cache:
        t=0
        for w in pl:
            ip=w.count('I')
            for n in range(5,nmax+1):
                r=j-1-ip
                if 0<=r<=n-5: t+=math.comb(n-5,r)
        cache[key]=t
    return cache[key]
for (x,g0,dR),mult in grp.items():
    ls=x-14*L3
    for n in range(1,5):
        for w in itertools.product('DI',repeat=n):
            if w[0]!='I': continue
            g=g0
            for l in w: g=bk(g,l)
            j=w.count('I')
            if g==10 and ls+n-j*L3<L144: outl[j]+=F(mult,3**(j+2))
    for j in range(1,JMAX+1):
        lim=144*3**(14+j); nmax=lim.bit_length()-1-x
        if 2**(x+nmax)>=lim: nmax-=1
        if nmax>=5: outl[j]+=F(mult*cumcount(j,nmax),3**(j+2))
base=sum(lowdet.values()); acc=base
print('UNFUNDED lower gates: first moment; deterministic part =',float(base),{b:str(v) for b,v in sorted(lowdet.items())})
for j in range(1,JMAX+1):
    acc+=outl[j]
    if j<=6 or j in (12,30,50,100,200,300) or j==JMAX: print('  X-depth<=%d: term %.4e cum %.6e'%(14+j,float(outl[j]),float(acc)))
# --- 5. brute-force check of section 3 for j<=JB
if len(sys.argv)>3:
    JB=int(sys.argv[3]); bu=defaultdict(F); bf=defaultdict(F); bl=defaultdict(F)
    for (x,G,ls,lm) in frontx:
        s0=F(2)**x/F(3)**14
        # exact forward min of frontier vertex is only known in log; use it as a float bound and exact Fractions on the paid path
        st=[(x,14,G,s0,None,0,True)]
        while st:
            xx,b,GG,s,pm,j,first=st.pop()
            # pm = exact min slope over paid path points strictly forward of current (excluding frontier side, handled by lm)
            if j>=1:
                g16=(GG*pow(inv3,b,16))%16
                if g16==9 and s<1296:
                    bu[j]+=F(1,3**(j+4))
                    if (pm is None or 9*pm>=4*s) and min(ls,lm)>math.log2(s)+2-2*L3: bf[j]+=F(1,3**(j+4))
                if g16==10 and s<144: bl[j]+=F(1,3**(j+2))
            npm=s0 if pm is None else min(pm,s)
            if j>=1: npm=min(npm,s)
            if j<JB: st.append((xx+1,b+1,2*GG-3**b,s*2/3,npm,j+1,False))
            if not first and s*2<=2**14: st.append((xx+1,b,2*GG,s*2,npm,j,False))
    for j in range(1,JB+1):
        print(' CHECK j=%d brute: unf %s funded %s lower %s | formula: unf %s funded %s lower %s'%(j,bu[j],bf[j],bl[j],res[False][j],res[True][j],outl[j]))
import pickle
from collections import Counter
pickle.dump(Counter(x for (x,g,ls,lm) in front),open('frontx%d.pkl'%LC,'wb'))
