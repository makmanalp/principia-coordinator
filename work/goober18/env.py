import sys,os,random
os.chdir('<repo>/work/dingus14')
sys.path.insert(0,'<repo>/work/dingus14')
from fractions import Fraction as Fr
import cover as c
exec(open('cover2.py').read().split('cat=dict')[0])
from rows import v23
DON={9:'e',13:'d',19:'e',26:'e',45:'e'}
def member(x,gates): return [ (S,C) for S,C in gates if x%S==C]
def crt(q):
    M=q[0]*q[2]; return ((q[1]*q[2]*pow(q[2],-1,q[0])+q[3]*q[0]*pow(q[0],-1,q[2]))%M if M>1 else 0),M
random.seed(3)
for v,dn in DON.items():
    r=ROWS[v]; kind=cls(r['b'],r['bs'])
    fB=c.classes(r['b'],r['bs'],c.FOOT); fBfoot=fB
    if kind=='H2': fB=c.reduce_(fB|c.image_classes(r['b'],r['bs'],c.FOOT))
    x,xs=r[dn],r[dn+'s']
    fX=c.classes(x,xs,c.FOOT)
    lB=c.classes(r['b'],r['bs'],c.LOW)
    Q=full_cyl([fB,fX]); dQ=D(Q)
    QL=D(full_cyl([fB,fX,lB])) if lB else Fr(0)
    print('row',v,kind,'donor',dn.upper(),'| caller dens %.3e (classes %d, foot-only %.3e) donor dens %.3e (classes %d) | envelope %.4e (%d cyl) | inside Low superset %.3e'%(c.dens(fB),len(fB),c.dens(fBfoot),c.dens(fX),len(fX),dQ,len(Q),QL))
    print('   caller classes mod types',sorted({(v23(k[0])[0],v23(k[2])[1]) for k in fB})[:12], 'donor',sorted({(v23(k[0])[0],v23(k[2])[1]) for k in fX})[:12])
    for q in sorted(Q,key=lambda k:k[0]*k[2])[:3]:
        rr,M=crt(q)
        B0=r['b']+r['bs']*rr; X0=x+xs*rr
        gB=member(B0,c.FOOT); gX=member(X0,c.FOOT)
        # gates valid for all u?
        gBu=[g for g in gB if (r['bs']*M)%g[0]==0]; gXu=[g for g in gX if (xs*M)%g[0]==0]
        img=''
        if kind=='H2' and not gBu:
            h=(B0-82)//288; img='IMAGE u0=%d src=%d'%((h-1007)//1728 if (h-1007)%1728==0 else -1, 82+288*(4775+8192*((h-1007)//1728)))
        print('   t=%d mod %d (2^%d*3^%d): B=%d+%d u (2^%d 3^%d) gate %s %s; %s=%d+%d u gate %s'%(rr,M,*v23(M),B0,r['bs']*M,*v23(r['bs']*M),[(g[1],v23(g[0])) for g in gBu[:2]],img,dn.upper(),X0,xs*M,[(g[1],v23(g[0])) for g in gXu[:2]]))
    # sanity random
    ok=True
    for q in random.sample(Q,min(5,len(Q))):
        rr,M=crt(q)
        for _ in range(3):
            t=rr+M*random.getrandbits(80); B=r['b']+r['bs']*t
            okB=bool(member(B,c.FOOT))
            if kind=='H2' and not okB:
                h=(B-82)//288; okB=(h-1007)%1728==0 and bool(member(82+288*(4775+8192*((h-1007)//1728)),c.FOOT))
            ok&=okB and bool(member(x+xs*t,c.FOOT))
    print('   sanity',ok)
