# exact enumeration of first-link germ cells (affine, all-u) for the h=-1 Floor callers, d<=DMAX
import json, sys, random, functools
print=functools.partial(print,flush=True)
from fractions import Fraction as F
from collections import Counter, defaultdict
DMAX=int(sys.argv[1]) if len(sys.argv)>1 else 11
cls=[tuple(c) for c in json.load(open('classes.json'))]
# 127-image Floor balls as helper classes: c=82+288(127+288 t'), t' in ball mod 3^m
balls_t=[(95159,11),(3629481,14),(4082501,15),(6760608,15),(88087904,17)]
for t0,m in balls_t:
    cls.append((10,818,m+4,(82+288*(127+288*t0))%3**(m+4)))
balls_g=[((128+288*t0)%3**(m+2),m+2) for t0,m in balls_t]
def v3(n):
    e=0
    while n%3==0: n//=3; e+=1
    return e
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def prefix(x,A):
    e=0;k=0;o=0   # T^A(x) = (3^o x + k)/2^A
    for i in range(A):
        if x%2==0: e+=1; x//=2; 
        else: x=(3*x+1)//2; k=3*k+2**i; o+=1
    return e,o,k
import math
L=math.log2(1.5)
def emax(typ,d):  # largest E with lambda<1 at s=d+2:  2^(E-cap) (2/3)^s <1, exact integer test
    cap=10 if typ==0 else 12; s=d+2; E=cap
    while 2**(E+1-cap)*2**s < 3**s: E+=1
    return E if 2**(E-cap)*2**s<3**s else -1
pre=[[None,None] for _ in cls]
minEp=[99,99]; minOp=[99,99]
for ci,(A,r2,b,r3) in enumerate(cls):
    for typ in (0,1):
        x=r2 if typ==0 else (9*r2-1)%(1<<A)
        pre[ci][typ]=prefix(x,A)
        minEp[typ]=min(minEp[typ],pre[ci][typ][0]); minOp[typ]=min(minOp[typ],pre[ci][typ][1])
print('classes',len(cls),'minEp',minEp,'minOp',minOp)
# suffix nodes: backward tree from -1; node=(num,O) meaning y=num/3^O (not reduced), E evens.
# bounds
ES=max(emax(0,DMAX)-minEp[0], emax(1,DMAX)-minEp[1])
print('suffix E cap',ES)
# enumerate: store by E: list of (y Fraction-as (P,d) reduced, E)
nodes=[]  # (E, P, d) with y=P/3^d reduced (d=0 integer)
def rec(P,d,E,nonint):
    # y=P/3^d ; record
    nodes.append((E,P,d))
    # prepend even
    if E<ES: rec(2*P,d,E+1,nonint)
    # prepend odd: (2y-1)/3
    if d==0:
        if P==-1: return
        q=2*P-1
        if q%3==0: rec(q//3,0,E,nonint)
        else:
            if DMAX>=1: rec(q,1,E,1)
    else:
        if d+1<=DMAX: rec(2*P-3**d,d+1,E,nonint+1)
sys.setrecursionlimit(10000)
# start: -1 then must prepend even (first entry)
nodes.append((0,-1,0))
rec(-2,0,1,0)
print('suffix nodes',len(nodes))
byE=defaultdict(list)
for E,P,d in nodes: byE[(E,d)].append((P,d))
cells=[]  # (typ, ci, c0 as (P,d_c), E, n, s, D, g0 mod 3^D)
cnt=Counter()
for ci,(A,r2,b,r3) in enumerate(cls):
    for typ in (0,1):
        Ep,Op,kp=pre[ci][typ]
        dlim=DMAX+(2 if typ==1 else 0)
        for Es in range(0,min(ES,emax(typ,DMAX)-Ep)+1):
          E=Ep+Es
          for dd in sorted(set([0])|set(range(0,DMAX-Op+1))):
            for (P,d) in byE.get((Es,dd),()):
                  # x0 = (2^A y - kp)/3^Op, y=P/3^d
                  num=2**A*P-kp*3**d; den=d+Op
                  # x0=num/3^den ; type1: c0=(x0+1)/9
                  if typ==1: num=num+3**den; den+=2
                  e=v3(num) if num else 0
                  e=min(e,den); num//=3**e; den-=e
                  dc=den
                  if dc<1 or dc>DMAX+(2 if typ==1 else 0): continue
                  s=dc+2
                  cap=10 if typ==0 else 12
                  if not (2**(E-cap+s) < 3**s if E-cap+s>=0 else True): continue
                  n=E-cap+s
                  D=dc+b
                  # c = (num + 2^(n+5) g)/3^dc  = r3 mod 3^b
                  M=3**D
                  if n+5>=0: g0=(3**dc*r3-num)*pow(2**(n+5),-1,M)%M
                  else: g0=(3**dc*r3-num)*2**(-(n+5))%M
                  cells.append((typ,ci,num,dc,E,n,s,D,g0))
                  cnt[(typ,dc)]+=1
print('cells',len(cells))
print('by (type,d):',sorted(cnt.items()))
# 2-adic sanity + replay
def replay(cell,trials=3):
    typ,ci,num,dc,E,n,s,D,g0=cell; A,r2,b,r3=cls[ci]
    for _ in range(trials):
        k=random.randint(50,70)
        # h+1 = g = g0 mod 3^D and = 0 mod 2^k, odd cofactor
        M=3**D
        u=random.randrange(1,2**40)
        g=2**k*u; g+= ((g0-g)*pow(2**k,-1,M)%M)*2**k
        B=288*g-206
        cn=num*2**max(0,-(n+5))*0+num; 
        c=F(num,3**dc)+F(2**(n+5) if n+5>=0 else 1, (3**(s-2))*(1 if n+5>=0 else 2**(-(n+5))))*g
        if c.denominator!=1: return 'nonint'
        c=int(c)
        if c%(2**A)!=r2 or c%(3**b)!=r3: return 'class %d %d'%(c%(2**A)==r2, c%(3**b)==r3)
        if not (0<c<B): return 'size'
        x=c if typ==0 else 9*c-1
        S=set(); y=B
        for i in range(k+8): S.add(y); y=T(y)
        ok=False; y=x
        for j in range(k+E+dc+60):
            if y in S: ok=True;break
            y=T(y)
        if not ok: return 'nomeet'
    return 'ok'
random.seed(1)
samp=random.sample(cells,min(300,len(cells)))
print('replay:',Counter(replay(c) for c in samp))
# distribution of cells over unit classes mod 9 / 27 (measure-weighted and count)
for r in (2,3):
    w=defaultdict(F); 
    for typ,ci,num,dc,E,n,s,D,g0 in cells:
        if D>=r: w[g0%3**r]+=F(1,3**(D-r))
        else:
            for z in range(g0,3**r,3**D): w[z]+=1
    tot=sum(w.values())
    vals=sorted((float(x) for x in w.values()))
    print('mod 3^%d: classes hit %d of %d units; weighted mass per class min/median/max = %.3g %.3g %.3g ; floor class (g=%d) mass %.3g ; mean %.3g'%(r,len(w),2*3**(r-1),vals[0],vals[len(vals)//2],vals[-1],128%3**r,float(w.get(128%3**r,0)),float(tot)/(2*3**(r-1))))
# cells meeting the balls
for gb,mb in balls_g:
    hit=[]; share=F(0)
    for cell in cells:
        typ,ci,num,dc,E,n,s,D,g0=cell
        m=min(D,mb)
        if (g0-gb)%3**m==0:
            hit.append(cell); share+= F(1) if D<=mb else F(1,3**(D-mb))
    print('ball g=%d mod 3^%d: cells meeting %d, summed share %s'%(gb,mb,len(hit),float(share)), [ (c[0],c[3],c[7]) for c in hit[:5]])
# depth of agreement of nearest cell
best=Counter()
for gb,mb in balls_g:
    mx=0
    for cell in cells:
        D=cell[7]; g0=cell[8]; m=0
        while m<min(D,mb) and (g0-gb)%3**(m+1)==0: m+=1
        mx=max(mx,m)
    print(' ball mod 3^%d: deepest agreement of any cell = 3^%d'%(mb,mx))
mass=defaultdict(F); massD13=defaultdict(F)
for typ,ci,num,dc,E,n,s,D,g0 in cells:
    mass[(typ,dc)]+=F(1,3**D)
    if D>=13: massD13[(typ,dc)]+=F(1,3**D)
print('1.5*mass by (type,d):',[(k,'%.3g'%(1.5*float(x))) for k,x in sorted(mass.items())])
print('1.5*mass (cells with D>=13 only) by (type,d):',[(k,'%.3g'%(1.5*float(x))) for k,x in sorted(massD13.items())])
print('total 1.5*mass D>=13: %.4g'%(1.5*float(sum(massD13.values()))))
for gb,mb in balls_g:
    row=[]
    for r in range(2,13):
        w=F(0)
        for typ,ci,num,dc,E,n,s,D,g0 in cells:
            if (g0-gb)%3**min(D,r)==0:
                w+= F(1,3**(D-r)) if D>=r else F(1)
        row.append('%d:%.3g'%(r,float(w)))
    print('ball mod 3^%d: multiplicity-mass in ancestor class mod 3^r, relative to the class:'%mb,' '.join(row))
