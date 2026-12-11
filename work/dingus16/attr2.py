import json,re,sys,random,time,math
from math import gcd
from fractions import Fraction as Fr
S=sys.argv[1]; N=int(sys.argv[2]); L=S+'/lean/'
exec(open(S+'/py/lib.py').read())
DROP=set(sys.argv[4].split(',')) if len(sys.argv)>4 else set()
random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 1)
# ---- build sets (as residue classes; starts dropped: densities only)
data=json.load(open(S+'/data.json'))
CB=data['Row314FootRank.CompanionBook']; BK=data['Row314CarrySix.Book']; REG=data['Row314ConditionalInterior.Registered']
USED=[u for u in data['Row314TwoFamilyIndependentOne.Used'] if u[2].split('.')[-1] not in DROP]
print('USED lists',len(USED),'dropped',sorted(DROP),flush=True); CH=data['Row314WideSix.Chosen']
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

uidx={}
for f,rs,name in USED:
    nm=name.split('.')[-1]
    for c,m in rs: uidx.setdefault(m,{}).setdefault(c%m,set()).add(nm)
eidx={}
for f,gs,name in BK:
    for c,m in gs: eidx.setdefault(m,{}).setdefault(c%m,set()).add('EDGE')
for c,m in SIXIMG: eidx.setdefault(m,{}).setdefault(c%m,set()).add('SIXIMG')
def sources(b):
    s=set()
    if b%4608!=946: return s
    for idx in (uidx,eidx):
        for m,d in idx.items():
            v=d.get(b%m)
            if v: s|=v
    return s
def callers(x):
    out=[]
    for gsl,d in gidx.items():
        for bi,gc in d.get(x%gsl,()):
            if x>=gc:
                t=(x-gc)//gsl
                if books[bi].has1(t): out.append(BK[bi][0][0]+BK[bi][0][1]*t)
    return out
N=int(sys.argv[2]); ws=[float(tw/gsl) for bi,gc,gsl,tw in elems]
tot=0.0; excl_mass={}; fair={}; nsrc={}; kinds={}
for ei in random.choices(range(len(elems)),weights=ws,k=N):
    bi,gc,gsl,tw=elems[ei]; its=books[bi].items()
    t0,mm=random.choices(its,weights=[1.0/m for _,m in its])[0]
    x=gc+gsl*(t0+mm*random.getrandbits(80))
    if x%576!=82 or flt(x): continue
    v=1.0/kU0(x); tot+=v
    src=set()
    for b in callers(x): src|=sources(b)
    nsrc[len(src)]=nsrc.get(len(src),0)+v
    fam=frozenset(re.sub(r'\d+_\d+$','',s) for s in src)
    kinds[fam]=kinds.get(fam,0)+v
    for s in src: fair[s]=fair.get(s,0)+v/len(src)
    if len(src)==1:
        s=next(iter(src)); excl_mass[s]=excl_mass.get(s,0)+v
print('ENVELOPE after filters (share of H1 parents):',float(W*576)*tot/N,'samples',N,flush=True)
print('number of source lists per point:',{k:round(v/tot,4) for k,v in sorted(nsrc.items())})
print('source families:',[(sorted(k),round(v/tot,4)) for k,v in sorted(kinds.items(),key=lambda z:-z[1])[:12]])
top=sorted(fair.items(),key=lambda z:-z[1])
print('distinct source lists',len(top)); cum=0; out=[]
for i,(s,v) in enumerate(top):
    cum+=v
    if i<25: out.append((s,round(v/tot,4)))
    if i+1 in (10,25,50,100,200,400): print(' top',i+1,'lists carry fair share',round(cum/tot,4))
print('top lists (fair share):',out)
print('top exclusive:',[(s,round(v/tot,4)) for s,v in sorted(excl_mass.items(),key=lambda z:-z[1])[:15]])
