import sys,os,json,re,functools,time
print=functools.partial(print,flush=True)
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from model import *
from run1 import ROWS
s=src('TwoHelperCatalog.lean')
def arr(n): return [int(x) for x in re.search(r'def '+n+r' : Fin 10 → [^:]+ := !\[([^\]]*)\]',s).group(1).split(',')]
cell=arr('cell'); bB=arr('baseB'); sB=arr('stepB')
out={}
for v in [22,34,3,17,21,33,39,40,44,28,7,25,42]:
    r=ROWS[v]; t=time.time()
    h2=r['b']%2304==2098
    sD=shield(r['d'],r['ds'],2); sE=shield(r['e'],r['es'],2)
    J=inter(sD,sE)
    fB=foot(r['b'],r['bs'])
    JB=inter(J,fB)
    line='row %d %s: Shield D %.4g (%d cl), Shield E %.4g (%d cl), D&E %.4g (%d cl), D&E&Foot B %.4g (%d cl)'%(v,'H2' if h2 else 'H1',float(dens(sD)),len(sD),float(dens(sE)),len(sE),float(dens(J)),len(J),float(dens(JB)),len(JB))
    if not h2:
        sB_=shield(r['b'],r['bs'],2); line+=' ; Shield B %.4g ; all three %.4g'%(float(dens(sB_)),float(dens(inter(J,sB_))))
    if v in cell:
        i=cell.index(v); t0=(bB[i]-r['b'])//r['bs']; tm=sB[i]//r['bs']
        hit=[c for c in JB if tm%c[0]==0 and t0%c[0]==c[1]]
        line+=' ; catalogue annulus t=%d mod %d inside class %s (share of D&E&FootB: %.3g)'%(t0,tm,hit,float(Fr(1,tm)/dens(JB)) if JB else 0)
    print(line,'[%.0fs]'%(time.time()-t))
    out[v]=dict(dens=str(dens(JB)),classes=sorted([[str(a),str(b)] for a,b in JB],key=lambda c:int(c[0]))[:400],n=len(JB))
    json.dump(out,open('rows.json','w'))
print('lowfail',len(LOWFAIL))
