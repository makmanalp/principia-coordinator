# First moment of row-0-funded UPPER-endpoint gates in B's ordinary component, all depths.
# gate at y: y=9c-1, c=1 mod 9 (y=8 mod 81), c=10 mod 16 (germ(y)=9 mod 16), slope(y)<1296 (c<B),
# row 0 funding: 4c-1 -> 6c-1 -> 9c-1=y -> forward orbit of y; live iff every forward slope >= (4/9) slope(y).
import sys, pickle
from fractions import Fraction as F
from collections import defaultdict
X0=3378688; M14=3**14
cap=sys.argv[1]; JMAX=int(sys.argv[2])
verts=pickle.load(open(f'verts{cap}.pkl','rb'))
inv3=pow(3,-1,16)
def germ16(x,u,b,G): return (G*pow(inv3,b,16))%16   # X=2^(J+1) huge: slope term vanishes mod 16
def gate_measure(x,u,b,G):
    # Haar measure (in t) of X = X0 mod 3^14 with (2^x 3^u X + G)/3^b = 8 mod 81
    k=b+4; m=3**k
    rhs=(8*3**b-G)%m
    if u>=k: return 1 if rhs==0 else 0
    if rhs%3**u: return 0
    kk=k-u; mm=3**kk
    rho=(rhs//3**u)*pow(2,-x,mm)%mm
    if kk<=14: return F(1) if X0%mm==rho else F(0)
    return F(1,3**(kk-14)) if rho%M14==X0 else F(0)
det=defaultdict(F); detunf=defaultdict(F); ties=0; ex=[]
for k,(s,m) in verts.items():
    if s>=1296 or germ16(*k)!=9: continue
    g=gate_measure(*k)
    if g==0: continue
    b=k[2]
    detunf[b]+=g
    if m*9==s*4: ties+=1
    if m*9>=s*4:
        det[b]+=g; ex.append((k,float(s),float(m),g))
print('deterministic part (point depth b<=14): unfunded upper gates by depth:',{b:str(v) for b,v in sorted(detunf.items())})
print('row0-funded:',{b:str(v) for b,v in sorted(det.items())},'ties',ties)
for e in ex[:12]: print('  ex',e)
# ---- paid part: frontier = depth-14 vertices; backward words starting with I
fr=[(k,s,m) for k,(s,m) in verts.items() if k[2]==14]
print('frontier size',len(fr))
# pattern constants: last 4 backward letters (nearest y)
def bk(g,l): return (2*g)%16 if l=='D' else ((2*g-1)*inv3)%16
pats=[]
for p in range(16):
    w=[('D','I')[(p>>i)&1] for i in range(4)]   # w[0] applied first ... w[3] last (adjacent to y)
    g=0
    for l in w: g=bk(g,l)
    if g==9: pats.append(w)
print('patterns with germ 9 mod 16:',pats)
# forward-from-y walk: letters undone in order w[3],w[2],w[1],w[0],... ; state (n,i)= steps, I-count; ratio 3^i/2^n
NMAX=int(1.59*JMAX)+12
def ok(n,i,barrier): return (not barrier) or 9*3**i>=4*2**n
def table(barrier):
    # T[j][n] = number of forward words of length n with j I's, prefix cond, starts with reversed pattern in pats, last letter I ; n>=5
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
            # letter D (undo D): n+1,i ; letter I: n+1,i+1
            if ok(n+1,i,barrier): nxt[i]+=c
            if i+1<=JMAX and ok(n+1,i+1,barrier):
                nxt[i+1]+=c
                T[i+1][n+1]=T[i+1].get(n+1,0)+c    # word ends here with last letter I
        cur=nxt; n+=1
    return T
import bisect
res={}
for barrier in (True,False):
    T=table(barrier)
    # cumulative over n
    cum=[]
    for j in range(JMAX+1):
        ns=sorted(T[j]); acc=0; cs=[]
        for n in ns: acc+=T[j][n]; cs.append(acc)
        cum.append((ns,cs))
    out=defaultdict(F)
    # short words n<=4: direct
    import itertools
    for k,s,m in fr:
        x,u,b,G=k; g0=germ16(*k); R=min(F(1),m/s)
        for n in range(1,5):
            for w in itertools.product('DI',repeat=n):
                if w[0]!='I': continue
                g=g0; 
                for l in w: g=bk(g,l)
                if g!=9: continue
                j=w.count('I'); sy=s*F(2)**n/F(3)**j
                if sy>=1296: continue
                if barrier:
                    # forward from y: undo letters in reverse
                    nn=ii=0; good=True
                    for l in reversed(w):
                        nn+=1; ii+=(l=='I')
                        if 9*3**ii<4*2**nn: good=False;break
                    if not good or 9*m<4*sy: continue
                out[j]+=F(1,3**(j+4))
        for j in range(1,JMAX+1):
            ns,cs=cum[j]
            if not ns: continue
            # n limit: 2^(x+n) < 1296*3^(14+j) ; and (barrier) 2^n*4 <= 9*3^j*R
            lim=1296*3**(14+j)
            nmax=lim.bit_length()-1-x
            if 2**(x+nmax)>=lim: nmax-=1
            if barrier and R<1:
                q=F(9*3**j)*R/4
                n2=(q.numerator//q.denominator).bit_length()-1
                nmax=min(nmax,n2)
            idx=bisect.bisect_right(ns,nmax)
            if idx: out[j]+=F(cs[idx-1],3**(j+4))
    res[barrier]=out
for barrier in (True,False):
    out=res[barrier]; d=(det if barrier else detunf)
    base=sum(d.values()); acc=base
    print('ROW0-FUNDED' if barrier else 'UNFUNDED','upper gates, first moment. deterministic part=',float(base))
    for j in range(1,JMAX+1):
        acc+=out[j]
        if j<=12 or j%10==0 or j==JMAX: print('  point X-depth<=%d: term %.4e cumulative %.6e'%(14+j,float(out[j]),float(acc)), ' (x3^10: %s)'%str(out[j]*3**10) if j<=6 else '')
