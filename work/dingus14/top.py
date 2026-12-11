import sys
sys.path.insert(0,'<repo>/work/dingus14')
import cover as c
from rows import ROWS,v23
from math import gcd
def whole(c0,s,gates):
    return [(S,C) for S,C in gates if s%S==0 and c0%S==C]
for i,rr,M in ((7,252,3888),(22,218,768),(42,7884,104976),(25,8056,746496),(34,19537,41472),(9,None,None),(13,None,None),(19,None,None)):
    r=ROWS[i]
    if rr is None: continue
    out=[]
    for nm,(a,s) in (('B',(r['b'],r['bs'])),('D',(r['d'],r['ds'])),('E',(r['e'],r['es']))):
        a2=a+s*rr; s2=s*M; w=whole(a2,s2,c.FOOT)
        out.append('%s=%d+2^%d*3^%d u, Foot gate (C mod S)=%d mod 2^%d*3^%d'%(nm,a2,*v23(s2),w[0][1] if w else -1,*(v23(w[0][0]) if w else (0,0))))
    print('row',i,'t=%d+%d u:'%(rr,M)); [print('   ',o) for o in out]
