import sys,os,re
sys.path.insert(0,'<repo>/work/dunce7')
from model import *
srcb=open(L+'TwoHelperBook.lean',encoding='utf8').read()
ROWS=[]
for m in re.finditer(r'⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(true|false),(true|false),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩',srcb):
    g=m.groups(); ROWS.append(dict(b=int(g[0]),bs=int(g[1]),d=int(g[2]),ds=int(g[3]),e=int(g[4]),es=int(g[5])))
DEPTH=2
for v,dn in ((13,'d'),(9,'e'),(19,'e')):
    r=ROWS[v]; x,xs=r[dn],r[dn+'s']; b,bs=r['b'],r['bs']
    fX=foot(x,xs); sX=shield(x,xs,DEPTH); rX=rebooked(x,xs,DEPTH)
    fB=foot(b,bs)
    print('row',v,'donor',dn.upper(),'foot %.4g rebooked %.4g direct %.4g cheapedge %.4g SHIELD %.6g (classes %d)'%(float(dens(fX)),float(dens(rX)),float(dens(direct(x,xs))),float(dens(cheapedge(x,xs))),float(dens(sX)),len(sX)),flush=True)
    print('   caller foot %.4g ; caller-foot & donor-foot %.4g ; caller-foot & donor-SHIELD %.6g'%(float(dens(fB)),float(dens(inter(fB,fX))),float(dens(inter(fB,sX)))),flush=True)
    if v==19:
        sB=shield(b,bs,DEPTH)
        q=inter(sB,sX)
        print('   caller SHIELD %.6g ; caller-SHIELD & donor-SHIELD %.6g'%(float(dens(sB)),float(dens(q))),flush=True)
        print('   top classes',sorted(q,key=lambda k:k[0])[:4],flush=True)
    else:
        q=inter(fB,sX); print('   top classes',sorted(q,key=lambda k:k[0])[:4],flush=True)
    print('   donor shield top',sorted(sX,key=lambda k:k[0])[:4],flush=True)
