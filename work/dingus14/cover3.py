import sys,json,re,random,glob
from fractions import Fraction as Fr
sys.path.insert(0,'<repo>/work/dingus14')
import cover as c
exec(open('<repo>/work/dingus14/cover2.py').read().split('cat=dict')[0])
from rows import v23
from rows import ROWS,cls
X=c.X
def prog(fn,defname):
    out=[]
    for line in open(X+fn,encoding='utf8'):
        if line.startswith('def '+defname+' '):
            out+= [(int(a),int(m)) for a,m in re.findall(r'h=(\d+)\+(\d+)\*t',line)]
            out+= [(int(r),int(m)) for m,r in re.findall(r'h%(\d+)=(\d+)',line)]
    return out
CHEAP=prog('Row314CheapOne.lean','Cheap'); SPL=prog('Row314CheapOneSplice.lean','Splice')
INTR=sum((prog('Row314JointInteriorPaid.lean',n) for n in ('Part0','Part1','Part2')),[])
SIX=[(226,512),(307,2048),(4775,8192),(6661,9216),(3921,20736),(937,73728)]
cells=set()
for fn in sorted(glob.glob(X+'*.lean')):
    t=open(fn,encoding='utf8').read()
    for a,m in re.findall(r'Cells A X G \((\d+)\+(\d+)\*z\)',t): cells.add((7+8*int(a),8*int(m)))
EXH=[(20871,32768)]+SIX+CHEAP+SPL+INTR
print('excl lists: cheap',len(CHEAP),'splice',len(SPL),'interior',len(INTR),'direct cells',len(cells))
def hgates(L): return {(288*m,(82+288*a)%(288*m)) for a,m in L}
EX=hgates(EXH); EXC=hgates(cells)
# stratum densities
f1=c.dens(c.classes(82,576,c.FOOT)); ex1=D(full_cyl([c.classes(82,576,c.FOOT),c.classes(82,576,EX)]))
mid=c.reduce_(c.classes(2098,2304,c.FOOT)|c.image_classes(2098,2304,c.FOOT)); f2=c.dens(mid)
ex2=D(full_cyl([mid,c.classes(2098,2304,EX)])); ex2c=D(full_cyl([mid,c.classes(2098,2304,EX|EXC)]))
print('Foot density among even h %.6e ; minus special/Six/Cheap/Splice/Interior %.6e'%(f1,f1-ex1))
print('Middle density among h=7 mod 8 %.6e ; minus named excl %.6e ; minus also all direct cells %.6e'%(f2,f2-ex2,f2-ex2c))
tot={'H1':Fr(0),'H2':Fr(0)}; totx={'H1':Fr(0),'H2':Fr(0)}; raw={'H1':Fr(0),'H2':Fr(0)}
random.seed(7)
def member(x,gates): return any(x%S==C for S,C in gates)
for i,r in enumerate(ROWS):
    kind=cls(r['b'],r['bs']); hs=r['bs']//288; per=2 if kind=='H1' else 8
    raw[kind]+=Fr(per,hs)
    fB=c.classes(r['b'],r['bs'],c.FOOT)
    if kind=='H2': fB=c.reduce_(fB|c.image_classes(r['b'],r['bs'],c.FOOT))
    fD=c.classes(r['d'],r['ds'],c.FOOT); fE=c.classes(r['e'],r['es'],c.FOOT)
    Q=full_cyl([fB,fD,fE])
    if not Q: continue
    ex=c.classes(r['b'],r['bs'],EX|(EXC if kind=='H2' else set()))
    dQ=D(Q); dX=D(full_cyl([fB,fD,fE,ex])) if ex else Fr(0)
    tot[kind]+=dQ*Fr(per,hs); totx[kind]+=(dQ-dX)*Fr(per,hs)
    # sanity: direct membership on random points of 3 cylinders
    ok=True
    for q in random.sample(Q,min(3,len(Q))):
        M=q[0]*q[2]; rr=(q[1]*q[2]*pow(q[2],-1,q[0])+q[3]*q[0]*pow(q[0],-1,q[2]))%M if M>1 else 0
        for _ in range(3):
            t=rr+M*random.getrandbits(90)
            B=r['b']+r['bs']*t
            okB=member(B,c.FOOT)
            if kind=='H2' and not okB:
                h=(B-82)//288
                okB=(h-1007)%1728==0 and member(82+288*(4775+8192*((h-1007)//1728)),c.FOOT)
            ok&=okB and member(r['d']+r['ds']*t,c.FOOT) and member(r['e']+r['es']*t,c.FOOT)
    q=min(Q,key=lambda k:k[0]*k[2]); M=q[0]*q[2]; rr=(q[1]*q[2]*pow(q[2],-1,q[0])+q[3]*q[0]*pow(q[0],-1,q[2]))%M if M>1 else 0
    print('row %2d %s envelope %.4e of t; after excl %.4e; in-stratum density %.3e; sanity %s; largest cylinder t=%d mod %d (=2^%d*3^%d)'%(i,kind,dQ,dQ-dX,float(dQ*Fr(per,hs)),ok,rr,M,*v23(M)))
for k in tot: print(k,'raw book density in class %.4e ; envelope %.4e ; envelope minus excl %.4e'%(raw[k],tot[k],totx[k]))
