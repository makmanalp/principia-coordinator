import sys; sys.path.insert(0,"<repo>/work/doofus7")
from fractions import Fraction as Fr
from data import *
INF=10**9
def val(q,p):
    q=Fr(q)
    if q==0: return INF
    e=0;n=q.numerator;d=q.denominator
    while n%p==0: n//=p;e+=1
    while d%p==0: d//=p;e-=1
    return e
def vi(n,p):
    e=0
    while n%p==0: n//=p;e+=1
    return e
KREQ=[0]
def cond(aff,S,C,h0):
    """b=al+be*h, h=h0 2-adically, h in Z_3 free. Return 3-adic ball (r,m) of h with b=C mod S, or None."""
    al,be=aff
    a=vi(S,2)
    if val(al+be*h0-C,2)<a: return None
    b3=vi(S,3); v=val(be,3); w=val(C-al,3)
    if b3-v<=0:
        if w>=b3:
            KREQ[0]=max(KREQ[0],a-val(be,2)); return (0,0)
        return None
    if w<v: return None
    m=b3-v
    q=(C-al)/be   # 3-integral
    M=3**m
    r=q.numerator*pow(q.denominator,-1,M)%M
    KREQ[0]=max(KREQ[0],a-val(be,2))
    return (r,m)
def meet(x,y):
    if x is None or y is None: return None
    (r1,m1),(r2,m2)=x,y
    if (r1-r2)%3**min(m1,m2): return None
    return x if m1>=m2 else y
def simple(aff,L,h0,tag):
    out=[]
    for S,C,nm in L:
        x=cond(aff,S,C,h0)
        if x: out.append((x,tag+':'+nm+':%d+%d'%(C,S)))
    return out
def called(aff,h0):
    out=[]; al,be=aff
    for (fc,fs),gs,bk in PAIRED:
        for gi,(gc,gsl) in enumerate(gs):
            x=cond(aff,gsl,gc,h0)
            if not x: continue
            aff2=(fc+fs*(al-gc)/gsl, fs*be/gsl)
            for S,C,nm in FOOT:
                y=meet(x,cond(aff2,S,C,h0))
                if y: out.append((y,'called:%s[%d] foot %s:%d+%d'%(bk,gi,nm,C,S)))
    return out
def low(aff,h0):
    return simple(aff,INT,h0,'int')+simple(aff,DIR,h0,'dir')+simple(aff,VIRT,h0,'virt')+called(aff,h0)
def ray(aff_h,h0,a,d,a2,d2,fn):
    # h=a+d t  and fn(parent(a2+d2 t))
    x=cond(aff_h,d,a,h0)
    if not x: return []
    al,be=aff_h
    affp=(82+288*(a2+d2*(al-a)/d), 288*d2*be/d)
    return [(y,'ray%d>'%a+tg) for b,tg in fn(affp,h0) if (y:=meet(x,b))]
def foot(aff,h0): return simple(aff,FOOT,h0,'foot')
def floor(h0):
    B=(Fr(82),Fr(288)); H=(Fr(0),Fr(1))
    return low(B,h0)+ray(H,h0,127,288,226,512,foot)+ray(H,h0,1007,1728,4775,8192,low)
def middle(h0):
    B=(Fr(82),Fr(288)); H=(Fr(0),Fr(1))
    return foot(B,h0)+ray(H,h0,1007,1728,4775,8192,foot)
def norm(balls):
    bs=sorted(set(b for b,_ in balls),key=lambda x:x[1])
    keep=[]
    for r,m in bs:
        if not any((r-r2)%3**m2==0 for r2,m2 in keep): keep.append((r,m))
    return keep
def dens(bs): return sum(Fr(1,3**m) for r,m in bs)
if __name__=='__main__':
    for h0 in map(int,sys.argv[1:]):
        h0=Fr(h0); KREQ[0]=0
        F=floor(h0); M=middle(h0)
        nf=norm(F); nm=norm(M)
        print('== h0',h0,'Floor hits',len(F),'balls',nf,'density',dens(nf),'kreq',KREQ[0])
        for b,tg in sorted(F,key=lambda x:x[0][1]): print('   ',b,tg)
        print('   Middle balls',nm,'density*3^19',dens(nm)*3**19, 'hits',len(M))
