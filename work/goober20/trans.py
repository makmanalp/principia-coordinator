import json,re,sys,random,time,math
from math import gcd
from fractions import Fraction as Fr
S=sys.argv[1]; N=int(sys.argv[2]); L=S+'/lean/'
exec(open(S+'/py/lib.py').read())
random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 1)
# ---- build sets (as residue classes; starts dropped: densities only)
data=json.load(open(S+'/data.json'))
CB=data['Row314FootRank.CompanionBook']; BK=data['Row314CarrySix.Book']; REG=data['Row314ConditionalInterior.Registered']
USED=data['Row314TwoFamilyIndependentOne.Used']; CH=data['Row314WideSix.Chosen']
txt=open(L+'Row314RepriceLower.lean').read()
DIRECT=[(int(a),int(b)) for a,b in re.findall(r'DirectImages \((\d+)\+(\d+)\*t\)',txt)]
txt=open(L+'Row314TwoFamilyLower.lean').read()
SIXIMG=[(int(a),int(b)) for a,b in re.findall(r': SixImages \((\d+)\+(\d+)\*t\)',txt)]
seeds28=[c for c,m in [x for x in CB if x[2].endswith('b81_28')][0][1]]
Foot=CSet(); RS=CSet()
for f,gs,name in CB:
    leg=[c for c,m in gs]!=seeds28
    for c,m in gs:
        Foot.add(c,m)
        if leg:
            for x in restrict(c,m,82,576): RS.add(*x)
for f,gs,name in CH:
    for c,m in gs:
        for x in restrict(c,m,82,576):
            for y in Foot.inter(*x): RS.add(*y)
for c,m in DIRECT: RS.add(c,m)
TR=[(tuple(f),tuple(g)) for f,rs,name in REG for g in rs]
front=RS.items()
while front:
    new=[]
    for f,g in TR:
        for c,m in image(front,f,g):
            for x in restrict(c,m,82,576):
                if RS.add(*x): new.append(x)
    front=new
print('RShield classes',RS.n,flush=True)
C6=CSet()
for f,rs,name in USED:
    for c,m in rs:
        for x in restrict(c,m,946,4608): C6.add(*x)
for f,gs,name in BK:
    for c,m in gs:
        for x in restrict(c,m,946,4608): C6.add(*x)
for c,m in SIXIMG:
    for x in restrict(c,m,946,4608): C6.add(*x)
c6=C6.items(); print('CheapSix classes',len(c6),flush=True)
books=[]; gidx={}; elems=[]; W=Fr(0)
for bi,(f,gs,name) in enumerate(BK):
    fc,fs=f; ts=CSet()
    for a,m in c6:
        d=gcd(fs,m)
        if (a-fc)%d: continue
        mm=m//d
        ts.add(((a-fc)//d*pow(fs//d,-1,mm))%mm if mm>1 else 0,mm)
    ts=ts.prune(); books.append(ts)
    if not ts.n: continue
    tw=sum(Fr(1,mm) for _,mm in ts.items())
    for gc,gsl in gs:
        gidx.setdefault(gsl,{}).setdefault(gc%gsl,[]).append((bi,gc))
        elems.append((bi,gc,gsl,tw)); W+=tw/gsl
print('books with cheap callers',sum(1 for b in books if b.n),'gates',len(elems),'t-classes',sum(b.n for b in books),'sum density (H1 share, before filters)',float(W*576),flush=True)
excl=CSet()   # in h
for fn,nm in (('Row314CheapOne.lean','Cheap'),('Row314CheapOneSplice.lean','Splice')):
    line=[l for l in open(L+fn).read().split('\n') if l.startswith('def '+nm)][0]
    for a,b in re.findall(r'h=(\d+)\+(\d+)\*t',line): excl.add(int(a),int(b))
nI=0
for l in open(L+'Row314JointInteriorPaid.lean').read().split('\n'):
    if re.match(r'def Part\d',l):
        for b,a in re.findall(r'h%(\d+)=(\d+)',l): excl.add(int(a),int(b)); nI+=1
print('exclusion classes (Cheap,Splice,Interior)',excl.n,'interior',nI,flush=True)
def kU0(x):
    k=0
    for gsl,d in gidx.items():
        lst=d.get(x%gsl)
        if lst:
            for bi,gc in lst:
                if x>=gc: k+=books[bi].count((x-gc)//gsl)
    return k
def direct(x): return any((x-c)%m==0 for c,m in DIRECT)
def flt(x):
    h=(x-82)//288
    if h%512==226: return 'six226'
    if excl.has1(h): return 'checked'
    return None

FM={}
for f,g in TR: FM.setdefault(f,[]).append(g)
ridx={}
for f,gl in FM.items():
    for rc,rs in gl:
        if rc%576==82 and rs%576==0: ridx.setdefault(rs,{}).setdefault(rc%rs,[]).append((f,rc))
def inS0(x): return kU0(x)>0 or direct(x)
def parents(x):
    out=[]
    for rs,d in ridx.items():
        for f,rc in d.get(x%rs,()):
            if x>=rc: out.append(f[0]+f[1]*((x-rc)//rs))
    return out
def inS(x,d):
    if inS0(x): return True
    if d==0: return False
    return any(inS(y,d-1) for y in parents(x))
M=int(sys.argv[2]); add=0.0; addf=0.0; acc0=0; accd=0; pieces={}; sq=0.0; nsamp=0
T0=time.time()
for f,gl in FM.items():
    H1=[g for g in gl if g[0]%576==82 and g[1]%576==0]
    if not H1: continue
    for _ in range(M):
        t=random.getrandbits(80); b=f[0]+f[1]*t
        s0=inS0(b)
        if not s0 and not inS(b,2): continue
        acc0+=s0; accd+=1
        for rc,rs in H1:
            x=rc+rs*t
            if inS0(x): continue
            k=sum(1 for y in parents(x) if inS(y,2))
            w=576.0/rs/k/M
            if flt(x): addf+=w
            else:
                add+=w; h=(x-82)//288
                pieces[(rs,rc%rs)]=pieces.get((rs,rc%rs),0)+w
print('time',round(time.time()-T0,1),'accepted callers',accd,'of which in seed Shield',acc0)
print('Transition closure adds (H1 share, new beyond seed Shield, after filters):',add,'; filtered by Checked/226:',addf)
top=sorted(pieces.items(),key=lambda z:-z[1])[:15]
print('top receipt classes (slope,const):',[(a,'%.2e'%v) for a,v in top])
