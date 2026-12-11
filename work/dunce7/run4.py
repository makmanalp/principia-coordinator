import sys,os,json,re
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from model import *
from run1 import ROWS
s=src('TwoHelperCatalog.lean')
def arr(n): return [int(x) for x in re.search(r'def '+n+r' : Fin 10 → [^:]+ := !\[([^\]]*)\]',s).group(1).split(',')]
cell=arr('cell'); bB=arr('baseB'); sB=arr('stepB'); bD=arr('baseD'); sD=arr('stepD')
P=json.load(open('pieces.json'))
PIECES={7:(252,3888),22:(218,768),42:(7884,104976),25:(8056,746496),34:(19537,41472)}
for i,v in enumerate(cell):
    r=ROWS[v]
    assert (bB[i]-r['b'])%r['bs']==0 and sB[i]%r['bs']==0
    t0=(bB[i]-r['b'])//r['bs']; tm=sB[i]//r['bs']
    assert r['d']+r['ds']*t0==bD[i] and r['ds']*tm==sD[i]
    line='catalogue %d = raw row %d, t = %d + %d*k'%(i,v,t0,tm)
    if v in PIECES:
        p0,pm=PIECES[v]
        if (t0-p0)%gcd(pm,tm)==0 and tm%pm==0 and (t0-p0)%pm==0:
            u0=(t0-p0)//pm; um=tm//pm
            J=[(int(a),int(b)) for a,b in P[str(v)]['joint']]
            hit=[c for c in J if um%c[0]==0 and u0%c[0]==c[1]]
            line+=' | inside piece: u = %d + %d*k ; contained in joint class %s'%(u0,um,hit)
        else: line+=' | not inside the largest piece (t mod %d = %d, piece %d)'%(pm,t0%pm,p0)
    print(line)
