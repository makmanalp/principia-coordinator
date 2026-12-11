# Anchor densities: upper mask (Shield ⊆ Foot; LowDonors ⊆ ExtraCheap ∪ Interior.Donors) in cylinders h ≡ h0 mod 2^k, k large.
import sys,re; sys.path.insert(0,'<repo>/work/goober15')
from fractions import Fraction as Fr
from germ_z9 import *
def prog(fn,defname):
    out=[]
    for line in open(L+fn,encoding='utf8'):
        if line.startswith('def '+defname+' '):
            out+= [(int(m),int(a)) for a,m in re.findall(r'h=(\d+)\+(\d+)\*t',line)]
            out+= [(int(m),int(r)) for m,r in re.findall(r'h%(\d+)=(\d+)',line)]
    return out
SIX=[(512,226),(2048,307),(8192,4775),(9216,6661),(20736,3921),(73728,937),(32768,20871)]
CHEAP=prog('Row314CheapOne.lean','Cheap'); SPL=prog('Row314CheapOneSplice.lean','Splice')
INTR=sum((prog('Row314JointInteriorPaid.lean',n) for n in ('Part0','Part1','Part2')),[])
print('progs',len(CHEAP),len(SPL),len(INTR), 'max 2-exp over all donor sets',max(v(S,2) for nm in D for S,C in D[nm]))
def solve(S,C,h0,al,be,r0,j0):
    """h in r0+3^j0 Z_3 (and 2-adically at h0); B'=al+be*h (rational). classes of h with B' = C mod S."""
    a,b=v(S,2),v(S,3)
    B0=al+be*h0
    if B0.denominator%2==0: return None
    if (C-two_adic(B0,a))%(1<<a): return None
    # h=r0+3^j0 w ; B'=al2+be2*w
    al2=al+be*r0; be2=be*3**j0
    assert al2.denominator%3 and be2.denominator%3
    M=3**b
    A=al2.numerator*pow(al2.denominator,-1,M)%M
    e=0; num=be2.numerator
    while num%3==0: num//=3; e+=1
    if e>=b:
        return (r0%3**j0,j0) if (C-A)%M==0 else None
    if (C-A)%3**e: return None
    M2=3**(b-e)
    Bq=(num*pow(be2.denominator,-1,M2))%M2
    w=(((C-A)//3**e)*pow(Bq,-1,M2))%M2
    return ((r0+3**j0*w)%3**(j0+b-e), j0+b-e)
def hits(names,h0,al,be,r0,j0):
    out=[]
    for nm in names:
        for S,C in D[nm]:
            x=solve(S,C,h0,al,be,r0,j0)
            if x: out.append(x)
    return out
LOW=('ExtraCheap','InteriorDonors')
for h0 in [int(x) for x in sys.argv[1:]]:
    h0f=Fr(h0)
    ex=[]
    for P in (SIX,CHEAP,SPL,INTR):
        ex+=[x for m,r in P if (x:=h_cong_to_h3(m,r,h0f))]
    if h0%2==0:
        F=hits(('Foot',),h0f,Fr(82),Fr(288),0,0)
        m0=measure(F); m1=measure(F,ex) if F else 0
        print('h0=%d B0=%d own-one: Foot balls %s density %s after excl %s (%.3g)'%(h0,82+288*h0,norm(F),m0,m1,float(m1)))
    else:
        dF=hits(('Foot',),h0f,Fr(82),Fr(288),0,0); dL=hits(LOW,h0f,Fr(82),Fr(288),0,0)
        i127=[]; iF=[]; iL=[]
        if h0%32==31: i127=hits(('Foot',),h0f,Fr(146),Fr(512),1,2)
        if h0%64==47:
            al=Fr(1375282)-Fr(4096*1007,3); be=Fr(4096,3)
            iF=hits(('Foot',),h0f,al,be,8,3); iL=hits(LOW,h0f,al,be,8,3)
        floor=dL+i127+iL; mid=dF+iF
        print('h0=%d B0=%d comp5: directFoot %d directLow %d img127 %d img1007Foot %d img1007Low %d excl-hits %d'%(h0,82+288*h0,len(dF),len(dL),len(i127),len(iF),len(iL),len(ex)))
        mf=measure(floor,ex) if floor else 0; mk=measure(floor+mid,ex) if floor+mid else 0
        print('   Floor density %s (%.3g)  Keep density %s (%.3g)  Middle-only %s ; balls floor %s mid %s'%(mf,float(mf),mk,float(mk),mk-mf,norm(floor)[:8],norm(mid)[:8]))
