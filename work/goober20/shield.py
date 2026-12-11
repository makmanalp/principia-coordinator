import json,re,sys,math,time
from fractions import Fraction as Fr
from math import gcd
S=sys.argv[1]; L=S+'/lean/'
data=json.load(open(S+'/data.json'))
T0=time.time()
def log(*a): print('[%5.1fs]'%(time.time()-T0),*a,flush=True)
class RaySet:
    """union of rays {c+m t, t>=0}; idx[m][c%m]=min start"""
    def __init__(s): s.idx={}; s.n=0
    def has(s,c,m):
        for mm,d in s.idx.items():
            if m%mm==0:
                v=d.get(c%mm)
                if v is not None and v<=c: return True
        return False
    def add(s,c,m):
        if s.has(c,m): return False
        d=s.idx.setdefault(m,{}); r=c%m
        if r in d: d[r]=min(d[r],c)
        else: d[r]=c; s.n+=1
        return True
    def rays(s):
        return [(c,m) for m,d in s.idx.items() for c in d.values()]
    def prune(s):
        rs=sorted(s.rays(),key=lambda x:(x[1],x[0])); t=RaySet()
        for c,m in rs: t.add(c,m)
        return t
def restrict(c,m,r,M):
    """rays of (c,m) ∩ {x ≡ r mod M}"""
    g=gcd(m,M)
    if (r-c)%g: return []
    # c+m t ≡ r mod M
    mm=M//g; t0=((r-c)//g*pow(m//g,-1,mm))%mm if mm>1 else 0
    return [(c+m*t0,m*mm)]
def image(rays,f,g,need=None):
    """{g.c+g.s t : f.c+f.s t in ray}; rays iterable of (a,m)"""
    fc,fs=f; gc,gs=g; out=[]
    for a,m in rays:
        d=gcd(fs,m)
        if (a-fc)%d: continue
        mm=m//d
        t0=((a-fc)//d*pow(fs//d,-1,mm))%mm if mm>1 else 0
        tmin=max(0,-((fc-a)//fs)) if a>fc else 0
        if t0<tmin: t0+=((tmin-t0+mm-1)//mm)*mm
        out.append((gc+gs*t0,gs*mm))
    return out
def inter(c1,m1,c2,m2):
    g=gcd(m1,m2)
    if (c1-c2)%g: return None
    l=m1//g*m2
    # x ≡ c1 mod m1, x ≡ c2 mod m2
    k=((c2-c1)//g*pow(m1//g,-1,m2//g))%(m2//g) if m2//g>1 else 0
    x=c1+m1*k; lo=max(c1,c2)
    if x<lo: x+=((lo-x+l-1)//l)*l
    return (x,l)
def inter_sets(A,Bset):
    """rays of A (list) ∩ RaySet B -> list"""
    out=[]
    Bm=[(mm,d) for mm,d in Bset.idx.items()]
    for c,m in A:
        if Bset.has(c,m): out.append((c,m)); continue
        for mm,d in Bm:
            g=gcd(m,mm)
            if mm//g==1:
                v=d.get(c%mm)
                if v is not None: out.append((max(c, v+((c-v)%m if False else 0)) if v<=c else inter(c,m,v,mm)[0],m)) if v<=c else out.append(inter(c,m,v,mm))
                continue
            # need residues r in d with r ≡ c mod g
            key=(mm,g)
            sub=subidx.get(key)
            if sub is None:
                sub={}
                for r,v in d.items(): sub.setdefault(r%g,[]).append(v)
                subidx[key]=sub
            for v in sub.get(c%g,()):
                x=inter(c,m,v,mm)
                if x: out.append(x)
    return out
subidx={}
# ---------- data
CB=data['Row314FootRank.CompanionBook']; BK=data['Row314CarrySix.Book']; REG=data['Row314ConditionalInterior.Registered']
USED=data['Row314TwoFamilyIndependentOne.Used']; CH=data['Row314WideSix.Chosen']
def rays_of(src,cls=None):
    out=[]
    for c,m in src:
        if cls is None: out.append((c,m))
        else: out+=restrict(c,m,cls[0],cls[1])
    return out
txt=open(L+'Row314RepriceLower.lean').read()
DIRECT=[(int(a),int(b)) for a,b in re.findall(r'DirectImages \((\d+)\+(\d+)\*t\)',txt)]
txt=open(L+'Row314TwoFamilyLower.lean').read()
SIXIMG=[(int(a),int(b)) for a,b in re.findall(r': SixImages \((\d+)\+(\d+)\*t\)',txt)]
log('direct',len(DIRECT),'siximg',len(SIXIMG))
b81_28=[x for x in CB if x[2].endswith('b81_28')][0]
seeds28=[c for c,m in b81_28[1]]
# Foot hull, LegacyH1 hull
Foot=RaySet(); Legacy=RaySet()
for f,gs,name in CB:
    leg=[c for c,m in gs]!=seeds28
    for c,m in gs:
        Foot.add(c%m,m)
        if leg:
            for x in restrict(c%m,m,82,576): Legacy.add(*x)
log('Foot classes',Foot.n,'Legacy rays',Legacy.n)
# Needed: 82 mod 576, Foot, value g t for g in Chosen
need_raw=[]
for f,gs,name in CH:
    for c,m in gs: need_raw+=restrict(c,m,82,576)
Needed=inter_sets(need_raw,Foot)
log('Needed raw',len(need_raw),'∩Foot',len(Needed))
RS=RaySet()
for c,m in Legacy.rays(): RS.add(c,m)
for c,m in Needed: RS.add(c,m)
for c,m in DIRECT:
    assert c%576==82 and m%576==0
    RS.add(c,m)
log('RSeed rays',RS.n)
TR=[(f,g) for f,rs,name in REG for g in rs]
def close(X,front,maxdepth,label):
    depth=0; stats=[]
    while front and depth<maxdepth:
        depth+=1; new=[]
        for f,g in TR:
            for c,m in image(front,f,g):
                for x in restrict(c,m,82,576):
                    if X.add(*x): new.append(x)
        front=new
        dens=sum(Fr(576,m) for c,m in new)
        log(label,'depth',depth,'new rays',len(new),'sum dens(H1 share)',float(dens))
        stats.append((depth,len(new),float(dens)))
    return front,stats
RSfront,rstats=close(RS,RS.rays(),int(sys.argv[2]),'RShield')
log('RShield rays',RS.n,'open frontier',len(RSfront))
# CheapSix
Cheap6=RaySet()
for f,rs,name in USED:
    for c,m in rs:
        for x in restrict(c,m,946,4608): Cheap6.add(*x)
n1=Cheap6.n
for f,gs,name in BK:
    for c,m in gs:
        for x in restrict(c,m,946,4608): Cheap6.add(*x)
n2=Cheap6.n
for c,m in SIXIMG:
    for x in restrict(c,m,946,4608): Cheap6.add(*x)
log('CheapSix rays: SixDonor',n1,'+edge',n2-n1,'+siximg',Cheap6.n-n2)
c6=Cheap6.rays()
# Edge images of CheapSix
EI=RaySet(); tot=0; nb=0
for f,gs,name in BK:
    fc,fs=f
    ts=RaySet()
    for a,m in c6:
        d=gcd(fs,m)
        if (a-fc)%d: continue
        mm=m//d
        t0=((a-fc)//d*pow(fs//d,-1,mm))%mm if mm>1 else 0
        if a>fc:
            tmin=-((fc-a)//fs)
            if t0<tmin: t0+=((tmin-t0+mm-1)//mm)*mm
        ts.add(t0,mm)
    if not ts.n: continue
    ts=ts.prune(); nb+=1; tot+=ts.n*len(gs)
    for gc,gsl in gs:
        for t0,mm in ts.rays():
            for x in restrict(gc+gsl*t0,gsl*mm,82,576): EI.add(*x)
    if nb%50==0: log('books',nb,'pairs',tot,'EI',EI.n,'moduli',len(EI.idx))
log('books with cheap callers',nb,'of',len(BK),'t-rays x gates',tot)
log('EdgeImg(CheapSix) own-one rays',EI.n)
seedA=inter_sets(EI.rays(),RS)
log('∩RShield',len(seedA))
SH=RaySet()
for c,m in DIRECT: SH.add(c,m)
for c,m in sorted(seedA,key=lambda x:(x[1],x[0])): SH.add(c,m)
log('Shield seed rays',SH.n)
front,sstats=close(SH,SH.rays(),int(sys.argv[2]),'Shield')
SH=SH.prune(); RS=RS.prune()
log('Shield rays',SH.n,'frontier',len(front))
json.dump(dict(shield=SH.rays(),rshield=RS.rays(),direct=DIRECT,front=front,rfront=RSfront,sstats=sstats,rstats=rstats,cheapsix=c6),open(S+'/shield.json','w'))
