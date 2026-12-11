import sys,time
sys.path.insert(0,'<repo>/work/dingus14')
t=time.time(); import cover as c; print('load',time.time()-t,len(c.FOOT))
from rows import ROWS
r=ROWS[7]
for nm,(a,s) in (('B',(r['b'],r['bs'])),('D',(r['d'],r['ds'])),('E',(r['e'],r['es']))):
    t=time.time(); cl=c.classes(a,s,c.FOOT); print(nm,len(cl),time.time()-t,flush=True)
    t=time.time(); print(' dens',float(c.dens(cl)),time.time()-t,flush=True)
