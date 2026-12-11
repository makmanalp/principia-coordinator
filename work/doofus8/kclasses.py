import sys,json,collections,math
sys.path.insert(0,"<repo>/work/doofus8"); from r2lib import *
from math import gcd
from fractions import Fraction as F
def inter(c1,m1,c2,m2):
    g=gcd(m1,m2)
    if (c1-c2)%g: return None
    l=m1//g*m2
    k=((c2-c1)//g*pow(m1//g,-1,m2//g))%(m2//g) if m2//g>1 else 0
    return ((c1+m1*k)%l,l)
five=(2098,2304)
def c5(cls):
    out=set()
    for c,s in cls:
        x=inter(c%s,s,*five)
        if x: out.add(x)
    return out
footc=c5((r,s) for s,R in foot.items() for r in R)
jic=c5((r,s) for s,R in ji.items() for r in R)
dsc=c5(direct); vlc=c5(vl)
cal=c5((c,s) for s,R in called.items() for r,L in R.items() for c,f in L)
def dens(S): return float(sum(F(2304,s) for c,s in S))
print('comp5 classes (count, sum share of comp5 callers): Foot',len(footc),dens(footc),'JI',len(jic),dens(jic),'DS',len(dsc),dens(dsc),'VL',len(vlc),dens(vlc),'Called-hull',len(cal),dens(cal))
# images: h=1007+1728t with S(parent(4775+8192t)); legacy h=127+288t with Foot(parent(226+512t))
def pull(cls,a,m,a2,m2):
    """classes of b=parent(a+m t) such that parent(a2+m2 t) in cls"""
    out=set()
    for c,s in cls:
        # 82+288(a2+m2 t) ≡ c mod s
        A=288*m2; B=(c-82-288*a2)
        g=gcd(A,s)
        if B%g: continue
        mm=s//g; t0=(B//g*pow(A//g,-1,mm))%mm if mm>1 else 0
        out.add(((82+288*(a+m*t0))%(288*m*mm),288*m*mm))
    return out
allfoot=set((r,s) for s,R in foot.items() for r in R)
img=pull(allfoot,1007,1728,4775,8192); leg=pull(allfoot,127,288,226,512)
print('ImgFoot',len(img),dens(img),'legacy',len(leg),dens(leg), 'legacy comp5?',len(c5(leg)))
lowhull=set((r,s) for s,R in ji.items() for r in R)|set((c%s,s) for c,s in direct)|set((c%s,s) for c,s in vl)|set((c%s,s) for s,R in called.items() for r,L in R.items() for c,f in L)
imgl=pull(lowhull,1007,1728,4775,8192); print('ImgLow-hull',len(imgl),dens(imgl))
mods=collections.Counter(s for c,s in footc)
print('foot comp5 moduli (top):',[(s//2304, n) for s,n in mods.most_common(12)])
json.dump(dict(foot=sorted(footc),img=sorted(img),leg=sorted(c5(leg)),ji=sorted(jic),ds=sorted(dsc),vl=sorted(vlc),cal=sorted(cal),imgl=sorted(imgl)),open(S+'d8kc.json','w'))
