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
# ---- Karp-Luby over seed elements
cum=[];acc=0.0
ws=[float(tw/gsl) for bi,gc,gsl,tw in elems]
tot_raw=0.0; tot_rs=0.0; tot_fin=0.0; n=0; pieces={}; byfl={}
T0=time.time(); sq=0.0
choices=random.choices(range(len(elems)),weights=ws,k=N)
for ei in choices:
    bi,gc,gsl,tw=elems[ei]; ts=books[bi]
    its=ts.items(); t0,mm=random.choices(its,weights=[1.0/m for _,m in its])[0]
    t=t0+mm*random.getrandbits(80); x=gc+gsl*t
    n+=1
    if x%576!=82: continue
    k=kU0(x); v=1.0/k
    tot_raw+=v
    if not RS.has1(x): continue
    tot_rs+=v
    fl=flt(x)
    if fl: byfl[fl]=byfl.get(fl,0)+v; continue
    tot_fin+=v; sq+=v*v
    h=(x-82)//288; q=h//2
    for key in (('h mod 64',h%64),('q mod 27',q%27),('gate slope',gsl),('2-adic v2(3h+2)',min(12,((3*h+2)&-(3*h+2)).bit_length()-1)),('direct' ,direct(x)),('gate class (slope,const mod slope)',(gsl,gc%gsl)),('h mod 512',h%512),('q mod 243',q%243),('book',BK[bi][2].split('.')[-1])):
        pieces.setdefault(key[0],{}); pieces[key[0]][key[1]]=pieces[key[0]].get(key[1],0)+v
Wf=float(W)*576
est=lambda s: Wf*s/n
se=Wf*math.sqrt(max(sq/n-(tot_fin/n)**2,0)/n)
print('samples',n,'time',round(time.time()-T0,1))
print('EdgeImg(CheapSix) union, H1 share            :',est(tot_raw))
print('  ∩ RShield  (= Shield seed minus Direct-only):',est(tot_rs))
print('  minus h≡226 mod 512, Cheap, Splice, Interior:',est(tot_fin),'± %.2e (1 s.e.)'%se)
print('  removed by filters:',{k:est(v) for k,v in byfl.items()})
for k,d in pieces.items():
    top=sorted(d.items(),key=lambda z:-z[1])[:16]
    print(k,len(d),'classes; top:',[(a,round(v/tot_fin,4)) for a,v in top])

# ---- Direct rays and Transition images
dsum=sum(Fr(576,m) for c,m in DIRECT)
dk=0; dn=20000; dchk=0
for _ in range(dn):
    c,m=random.choices(DIRECT,weights=[1.0/m for c,m in DIRECT])[0]
    x=c+m*random.getrandbits(80)
    if kU0(x)==0:
        k=sum(1 for c2,m2 in DIRECT if (x-c2)%m2==0)
        if flt(x): dchk+=1.0/k
        else: dk+=1.0/k
print('Direct rays: sum density',float(dsum),'; new beyond EdgeImg, after filters:',float(dsum)*dk/dn,'; filtered:',float(dsum)*dchk/dn)
FM={}
for f,g in TR: FM.setdefault(f,[]).append(g)
tsum=0.0; tall=0.0
for f,gl in FM.items():
    hit=0; M=1500
    for _ in range(M):
        x=f[0]+f[1]*random.getrandbits(80)
        if kU0(x)>0 or direct(x): hit+=1
    img=sum(576.0/g[1] for g in gl if (g[0]%576==82 and g[1]%576==0))
    part=[g for g in gl if not (g[1]%576==0)]
    tall+=img; tsum+=img*hit/M
    if hit: print('  interior caller',f,'P(Shield0)=',hit/M,'image density',img,'partial gates',len(part))
print('Transition images: total image density if every interior caller were shielded',tall,'; weighted by P(caller in seed Shield) (upper bound for depth-1 additions):',tsum)
json.dump(dict(W=Wf,n=n,raw=est(tot_raw),rs=est(tot_rs),fin=est(tot_fin),se=se),open(S+'/kl_%s.json'%(sys.argv[3] if len(sys.argv)>3 else 1),'w'))
