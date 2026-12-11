import sys,io,contextlib
sys.argv=['x']
with contextlib.redirect_stdout(io.StringIO()):
    exec(open('<repo>/work/goober15/dens.py').read())
import math
def callerballs(h0):
    h0f=Fr(h0)
    ex=[]
    for P in (SIX,CHEAP,SPL,INTR): ex+=[x for m,r in P if (x:=h_cong_to_h3(m,r,h0f))]
    if h0%2==0: return norm(hits(('Foot',),h0f,Fr(82),Fr(288),0,0)),ex
    dF=hits(('Foot',),h0f,Fr(82),Fr(288),0,0); iF=[]
    if h0%64==47:
        al=Fr(1375282)-Fr(4096*1007,3); be=Fr(4096,3); iF=hits(('Foot',),h0f,al,be,8,3)
    return norm(dF+iF),ex
def helper(h0,hp,n,s):
    # h_c = hp + 2^n 3^-s (h-h0);  c = 82+288 h_c = al + be*h
    lam=Fr(2)**n*Fr(3)**(-s)
    al=Fr(82)+288*(hp-lam*h0); be=288*lam
    r0,j0=(0,0) if s<=0 else (h0%3**s,s)
    res={}
    for nm in ('Foot','ExtraCheap','InteriorDonors','OwnOneDonors'):
        res[nm]=norm([x for S,C in D[nm] if (x:=solve(S,C,Fr(h0),al,be,r0,j0))])
    return res,(r0,j0)
for h0,hp,n,s in [(-17,-345,-2,-4),(-9,-344,7,0),(-4,-113,None,None),(-6,-177,None,None),(-17,-476,8,2)]:
    if n is None: continue
    balls,ex=callerballs(h0); tot=measure(balls,ex)
    res,dom=helper(h0,hp,n,s)
    print('== caller',h0,'helper',hp,(n,s),'ratio 2^%.3f'%(n-s*math.log2(3)),'caller balls',balls,'dens',tot,'integrality dom',dom)
    for nm,bl in res.items():
        cov=tot-measure(balls,ex+bl) if bl else 0
        print('   helper in',nm,': balls',bl[:10],len(bl),' covers',cov,'= %.4f of caller'%(float(cov/tot)))
        for b in balls:
            mb=measure([b],ex); c=mb-measure([b],ex+bl) if bl else 0
            if dom[1]: c2=mb-measure([b],ex+[dom]); 
            print('      ball',b,'covered frac',c/mb if mb else None)
