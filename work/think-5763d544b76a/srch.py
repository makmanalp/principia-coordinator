"""Cell-28 Floor: side-entrant single-helper search.
Buyer B(t)=B0+BS*t. Node at depth d: t=r+2^d v, x=T^(45+d)(B), y=T^(45+d)(9B-1) affine in v.
Helper H affine in v with T^a(H)=x and T^a(9H-1)=y (direct) or T^a(H)=y, T^a(9H-1)=x (exchanged), a<=A.
H must be < B, H%2304=2098, H%9437184!=6010930, and in a donor congruence (LowDonors)."""
import sys, json, math, time
from fractions import Fraction
D=int(sys.argv[1]); A=int(sys.argv[2]); out=sys.argv[3]
sys.setrecursionlimit(10000)
X=458780416876107908; XS=3**40
B=19051242651603663922; BS=504857282956046106624
don=json.load(open('<repo>/work/footprints/donors.json'))
GATES={}  # S -> {C: tag}
for tag,key in (('I','InteriorDonors'),('E','ExtraCheap')):
    for S,C in don[key]:
        GATES.setdefault(S,{}).setdefault(C,tag)
GL=[(S,(S&-S),S//(S&-S),cs) for S,cs in GATES.items()]
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def back(c,S,A,par):
    """dict form->(depth, old) ; old = descends from parent form par"""
    tree={(c,S):(0,False)}; layer=[((c,S),False)]
    for a in range(1,A+1):
        nl=[]
        for (c0,S0),old in layer:
            for f in ((2*c0,2*S0), (((2*c0-1)//3,2*S0//3) if (2*c0-1)%3==0 and S0%3==0 else None)):
                if f is None: continue
                o = old or (a==1 and f==par)
                tree[f]=(a,o); nl.append((f,o))
        layer=nl
    return tree
raws={9:[],288:[],2304:[]}
def sub(h,hs,d,r,M,R):
    G=math.gcd(hs,M)
    if (R-h)%G: return None
    per=M//G
    q=((R-h)//G)*pow(hs//G,-1,per)%per if per>1 else 0
    H=h+hs*q; inc=hs*per; t=r+(q<<d); dt=per<<d
    if dt&(dt-1): return None
    if not (0<H<B+BS*t and inc<=BS*dt): return None
    return (dt,t)
records=[]; stats={'nodes':0,'raw':0,'rawA0':0,'small':0,'row':0}
def gate_hits(h,hs,d,r,a,orient):
    # h+hs*v on t=r+2^d v
    stats['raw']+=1
    if a==0: stats['rawA0']+=1
    if not (0<h): return
    for M,R in ((9,1),(288,82),(2304,2098)):
        z=sub(h,hs,d,r,M,R)
        if z: raws[M].append(z)
    g0=math.gcd(hs,2304)
    if (h-2098)%g0: return
    stats['row']+=1
    for S,S2,S3,cs in GL:
        g=math.gcd(hs,S)
        hg=h%g
        for C,tag in cs.items():
            if C%g!=hg: continue
            # also need 2304 and gate jointly: lcm
            m=S*2304//math.gcd(S,2304)
            # CRT target: H = C mod S and H = 2098 mod 2304
            gg=math.gcd(S,2304)
            if (C-2098)%gg: continue
            # solve v: hs*v = C-h mod S ; hs*v = 2098-h mod 2304
            sols=None
            per=m//math.gcd(hs,m)
            # brute CRT via combined modulus
            # find target residue Rm mod m
            k=((2098-C)//gg*pow(S//gg,-1,2304//gg))%(2304//gg) if 2304//gg>1 else 0
            Rm=(C+S*k)%m
            G=math.gcd(hs,m)
            if (Rm-h)%G: continue
            q=((Rm-h)//G)*pow(hs//G,-1,per)%per if per>1 else 0
            H=h+hs*q; inc=hs*per
            t=r+(q<<d); dt=per<<d
            if dt&(dt-1): continue
            if H%9437184==6010930 and inc%9437184==0: continue
            if not (H<B+BS*t and inc<=BS*dt): stats['small']+=1; continue
            records.append((dt,t,45+d,a,orient,H,inc,S,C,tag))
def visit(d,r,x,s,y,j,px,py):
    stats['nodes']+=1
    if (x,s)==(y,j): return
    tx=back(x,s,A,px); ty=back(y,j,A,py)
    for (c,S),(a,o) in tx.items():
        k=(9*c-1,9*S)
        if k in ty:
            a2,o2=ty[k]; assert a2==a
            if not (o and o2): gate_hits(c,S,d,r,a,0)#x
    for (c,S),(a,o) in ty.items():
        k=(9*c-1,9*S)
        if k in tx:
            a2,o2=tx[k]; assert a2==a
            if not (o and o2): gate_hits(c,S,d,r,a,1)
    if d<D:
        for bit in (0,1):
            xa=x+s*bit; ya=y+j*bit
            nx=((3*xa+1)//2,3*s) if xa%2 else (xa//2,s)
            ny=((3*ya+1)//2,3*j) if ya%2 else (ya//2,j)
            visit(d+1,r+(bit<<d),nx[0],nx[1],ny[0],ny[1],(xa,2*s),(ya,2*j))
t0=time.time()
visit(0,0,X,XS,9*X+29,9*XS,None,None)
# verify each record on v=0,1,5
def It(n,k):
    for _ in range(k): n=T(n)
    return n
import random
random.seed(1)
vs=records if len(records)<100000 else random.sample(records,100000)
for dt,t,k,a,orient,H,inc,S,C,tag in vs:
    for v in (0,1,5):
        tt=t+dt*v; b=B+BS*tt; h=H+inc*v
        assert 0<h<b and h%2304==2098 and h%S==C
        lo,hi=It(b,k),It(9*b-1,k)
        if orient: assert It(h,a)==lo and It(9*h-1,a)==hi
        else: assert It(h,a)==hi and It(9*h-1,a)==lo
# union measure
seen={}
tot=Fraction(0); kept=0
for rec in sorted(records):
    dt,t=rec[0],rec[1]
    if any(t%m in rows for m,rows in seen.items()): continue
    seen.setdefault(dt,set()).add(t); tot+=Fraction(1,dt); kept+=1
def measure(recs):
    sn={}; tt=Fraction(0)
    for rec in sorted(recs):
        dt,t=rec[0],rec[1]
        if any(t%m in rows for m,rows in sn.items()): continue
        sn.setdefault(dt,set()).add(t); tt+=Fraction(1,dt)
    return tt
res={'D':D,'A':A,'stats':stats,'records':len(records),'disjoint':kept,'measure':str(tot),'measure_float':float(tot),
     'measure_a0':str(measure([r for r in records if r[3]==0])),
     'measure_a0_I':str(measure([r for r in records if r[3]==0 and r[9]=='I'])),
     'measure_I':str(measure([r for r in records if r[9]=='I'])),
     'raw9':str(measure(raws[9])),'raw288':str(measure(raws[288])),'raw2304':str(measure(raws[2304])),'raw9f':float(measure(raws[9])),'raw288f':float(measure(raws[288])),'raw2304f':float(measure(raws[2304])),
     'by_a':{a:sum(1 for r in records if r[3]==a) for a in range(A+1)},
     'time':time.time()-t0}
json.dump(res,open(out+'.json','w'),indent=1)
with open(out+'.csv','w') as f:
    f.write('period,t,clock,a,direct,H,HS,gate_mod,gate_res,tag\n')
    for rec in sorted(records): f.write(','.join(map(str,rec))+'\n')
print(res)
