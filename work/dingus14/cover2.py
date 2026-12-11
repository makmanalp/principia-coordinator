import sys,json
from fractions import Fraction as Fr
sys.path.insert(0,'<repo>/work/dingus14')
import cover as c
from rows import ROWS,cls
sys.setrecursionlimit(10000)
W=(1,0,1,0)
def full_cyl(sets):
    """disjoint cylinders (m2,r2,m3,r3) on which every set is full; exact partition of the intersection."""
    out=[]
    def rec(sets,m2,r2,m3,r3):
        if any(not s for s in sets): return
        if all(W in s for s in sets): out.append((m2,r2,m3,r3)); return
        if any(k[0]>1 for s in sets for k in s):
            for bit in (0,1):
                rec([frozenset((k[0]//2,k[1]//2,k[2],k[3]) if k[0]>1 else k for k in s if k[0]==1 or k[1]%2==bit) for s in sets],m2*2,r2+bit*m2,m3,r3)
        else:
            for dg in (0,1,2):
                rec([frozenset((1,0,k[2]//3,k[3]//3) if k[2]>1 else k for k in s if k[2]==1 or k[3]%3==dg) for s in sets],m2,r2,m3*3,r3+dg*m3)
    rec([frozenset(s) for s in sets],1,0,1,0)
    return out
def D(cyls): return sum(Fr(1,k[0]*k[2]) for k in cyls)
cat=dict(zip([3,7,17,22,28,33,34,39,40,44],zip([121333697182,2542075554,24275136305895,77969,7885712158,29187683866,1222225,2516163936117,40063303575,19730997470],[417942208512,6115295232,67706637778944,393216,208971104256,46438023168,1327104,2972033482752,46438023168,46438023168])))
res={}
for i,r in enumerate(ROWS):
    kind=cls(r['b'],r['bs'])
    fB=c.classes(r['b'],r['bs'],c.FOOT)
    if kind=='H2': fB=c.reduce_(fB|c.image_classes(r['b'],r['bs'],c.FOOT))
    lB=c.classes(r['b'],r['bs'],c.LOW)
    fD=c.classes(r['d'],r['ds'],c.FOOT); fE=c.classes(r['e'],r['es'],c.FOOT)
    Q=full_cyl([fB,fD,fE]); dQ=D(Q)
    QD=D(full_cyl([fB,fD])); QE=D(full_cyl([fB,fE])); QL=D(full_cyl([fB,fD,fE,lB])) if lB else Fr(0)
    dB=c.dens(fB)
    line='%2d %s caller %.3e low %.2e | D %.3e E %.3e | BDE %.3e (%d cyl, of which Low-superset %.2e) | BD %.3e BE %.3e'%(i,kind,dB,c.dens(lB),c.dens(fD),c.dens(fE),dQ,len(Q),QL,QD,QE)
    if i in cat:
        st,sd=cat[i]; a,b=c.split(sd); cc=(a,st%a,b,st%b)
        inside=any(cc[0]%q[0]==0 and cc[2]%q[2]==0 and cc[1]%q[0]==q[1] and cc[3]%q[2]==q[3] for q in Q)
        line+=' | cat 1/%d inside=%s share %.3g'%(sd,inside,float(Fr(1,sd)/dQ) if dQ else -1)
    print(line,flush=True)
    res[i]=dict(kind=kind,dB=str(dB),dQ=str(dQ),nQ=len(Q),QD=str(QD),QE=str(QE),QL=str(QL),top=sorted(Q,key=lambda k:k[0]*k[2])[:6])
json.dump(res,open('cover.json','w'))
