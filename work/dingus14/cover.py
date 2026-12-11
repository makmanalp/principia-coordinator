# Exact arithmetic envelope of the price-qualified part of the 46 raw TwoHelperBook rows,
# against the Foot gates of the public bundle row314-f538d383 (TwoFamilyIndependent). Text only.
import re,glob,sys,json
from math import gcd
from fractions import Fraction as Fr
from functools import lru_cache
sys.path.insert(0,'<repo>/work/dingus14')
from rows import ROWS,v23
X='<scratch>/g15b/x/Collatz/Community/Ledger/'
def gatesof(pat):
    S=set()
    for fn in sorted(glob.glob(X+pat)):
        for line in open(fn,encoding='utf8'):
            if line.startswith('def '):
                for c,s in re.findall(r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩',line): S.add((int(s),int(c)%int(s)))
    return S
FOOT=gatesof('Row314FootData*.lean'); XC=gatesof('Row314JointCheapData*.lean'); INT=gatesof('Row314InteriorBooks*.lean')
LOW=XC|INT
def split(n):
    a=0
    while n%2==0: n//=2;a+=1
    return 1<<a,n
def classes(c,s,gates):
    """t-classes {(m2,r2,m3,r3)} with c+s*t = C mod S for some gate."""
    out=set()
    for S,C in gates:
        g=gcd(s,S)
        if (C-c)%g: continue
        M=S//g
        if M==1: return {(1,0,1,0)}
        r=((C-c)//g*pow(s//g,-1,M))%M
        m2,m3=split(M); out.add((m2,r%m2,m3,r%m3))
    return reduce_(out)
def reduce_(cl):
    cl=set(cl); keep=set()
    for c in sorted(cl,key=lambda x:x[0]*x[2]):
        if not any(c[0]%k[0]==0 and c[2]%k[2]==0 and c[1]%k[0]==k[1] and c[3]%k[2]==k[3] for k in keep): keep.add(c)
    return keep
def meet(a,b):
    m2=max(a[0],b[0]); m3=max(a[2],b[2])
    if (a[1]-b[1])%min(a[0],b[0]) or (a[3]-b[3])%min(a[2],b[2]): return None
    return (m2,a[1] if a[0]>=b[0] else b[1],m3,a[3] if a[2]>=b[2] else b[3])
def inter(A,B):
    return reduce_({m for a in A for b in B for m in [meet(a,b)] if m})
def dens(cl):
    cl=frozenset(cl)
    return _d(cl)
@lru_cache(maxsize=None)
def _d(cl):
    if not cl: return Fr(0)
    if (1,0,1,0) in cl: return Fr(1)
    if any(c[0]>1 for c in cl):
        tot=Fr(0)
        for bit in (0,1):
            sub=frozenset((c[0]//2,c[1]//2,c[2],c[3]) if c[0]>1 else c for c in cl if c[0]==1 or c[1]%2==bit)
            tot+=_d(sub)
        return tot/2
    tot=Fr(0)
    for dg in (0,1,2):
        sub=frozenset((1,0,c[2]//3,c[3]//3) if c[2]>1 else c for c in cl if c[2]==1 or c[3]%3==dg)
        tot+=_d(sub)
    return tot/3
def image_classes(c,s,gates):
    # Image Foot: b = parent(1007+1728 u), Foot(parent(4775+8192 u)); for b=c+s t
    h0=(c-82)//288; hs=s//288
    g=gcd(hs,1728)
    if (1007-h0)%g: return set()
    M=1728//g; r=((1007-h0)//g*pow(hs//g,-1,M))%M if M>1 else 0
    # t=r+M w ; u=(h0+hs t-1007)/1728 = u0+us w
    u0=(h0+hs*r-1007)//1728; us=hs*M//1728
    cl=classes(82+288*(4775+8192*u0),288*8192*us,gates)
    out=set()
    for (m2,r2,m3,r3) in cl:   # w-classes -> t-classes t=r+M w
        Mw=m2*m3; rw=(r2*m3*pow(m3,-1,m2)+r3*m2*pow(m2,-1,m3))%Mw if Mw>1 else 0
        MM=M*Mw; rr=r+M*rw; a,b=split(MM); out.add((a,rr%a,b,rr%b))
    return reduce_(out)
if __name__=='__main__':
    from rows import cls
    cat=dict(zip([3,7,17,22,28,33,34,39,40,44],zip([121333697182,2542075554,24275136305895,77969,7885712158,29187683866,1222225,2516163936117,40063303575,19730997470],[417942208512,6115295232,67706637778944,393216,208971104256,46438023168,1327104,2972033482752,46438023168,46438023168])))
    res={}
    print('gates Foot',len(FOOT),'Low superset',len(LOW))
    for i,r in enumerate(ROWS):
        kind=cls(r['b'],r['bs'])
        fB=classes(r['b'],r['bs'],FOOT)
        if kind=='H2': fB=reduce_(fB|image_classes(r['b'],r['bs'],FOOT))
        lB=classes(r['b'],r['bs'],LOW)
        fD=classes(r['d'],r['ds'],FOOT); fE=classes(r['e'],r['es'],FOOT)
        Q=inter(inter(fB,fD),fE); Q1D=inter(fB,fD); Q1E=inter(fB,fE)
        dB,dD,dE,dQ=dens(fB),dens(fD),dens(fE),dens(Q)
        line='%2d %s | caller-in-%s %.3e (n=%d) lowhit %.2e | FootD %.3e FootE %.3e | qualified %.3e (n=%d) | B&D %.3e B&E %.3e'%(i,kind,'Foot' if kind=='H1' else 'Middle',dB,len(fB),dens(lB),dD,dE,dQ,len(Q),dens(Q1D),dens(Q1E))
        if i in cat:
            st,sd=cat[i]; a,b=split(sd); c=(a,st%a,b,st%b)
            inside=any(meet(c,q)==c for q in Q)
            line+=' | catalogue 1/%d inside=%s share-of-qualified %.3g'%(sd,inside,float(Fr(1,sd)/dQ) if dQ else -1)
        print(line,flush=True)
        res[i]=dict(kind=kind,dB=str(dB),dQ=str(dQ),Q=sorted(Q),QD=str(dens(Q1D)),QE=str(dens(Q1E)))
    json.dump(res,open('cover.json','w'))
