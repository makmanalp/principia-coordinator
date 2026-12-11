import sys,re
sys.path.insert(0,'<scratch>/zab')
from germ import *
def classes(name,lst,B0):
    out=[]
    for S,C in lst:
        x=B_cong_to_h3(S,C,B0)
        if x: out.append(x)
    return out
def prog(fn,defname):
    out=[]
    for line in open(L+fn,encoding='utf8'):
        if line.startswith('def '+defname+' '):
            out+= [(int(m),int(a)) for a,m in re.findall(r'h=(\d+)\+(\d+)\*t',line)]
            out+= [(int(m),int(r)) for m,r in re.findall(r'h%(\d+)=(\d+)',line)]
    return out
SIX=[(512,226),(2048,307),(8192,4775),(9216,6661),(20736,3921),(73728,937),(32768,20871)]
CHEAP=prog('Row314CheapOne.lean','Cheap'); SPL=prog('Row314CheapOneSplice.lean','Splice')
INTR=sum((prog('Row314JointInteriorPaid.lean',n) for n in ('Part0','Part1','Part2')),[])
CELLS=[]
for fn in ('Row314StratDirect.lean','Row314StratDirectMore.lean','Row314VirtualLocalRays.lean'):
    for line in open(L+fn,encoding='utf8'):
        m=re.search(r'\(grow : (\d+) ≤ .*Cells A X G \((\d+)\+(\d+)\*z\)',line)
        if m: CELLS.append((fn,int(m.group(2)),int(m.group(3)),int(m.group(1))))
print('progs: cheap',len(CHEAP),'splice',len(SPL),'interior',len(INTR),'cells',len(CELLS))
for h0,B0,label in ((Fraction(-1),Fraction(-206),'h=-1'),(Fraction(-2,3),Fraction(-110),'h=-2/3')):
    print('=====',label,'B0',B0)
    ex={}
    for nm,P in (('six',SIX),('cheap',CHEAP),('splice',SPL),('interior',INTR)):
        ex[nm]=[x for m,r in P if (x:=h_cong_to_h3(m,r,h0))]
    # direct cells: h=7+8v, v=v0 mod m  <=> h = 7+8 v0 mod 8m
    ex['cells']=[]
    for fn,v0,m,fee in CELLS:
        x=h_cong_to_h3(8*m,7+8*v0,h0)
        if x: ex['cells'].append((x,fn,v0,m,fee))
    for k,vv in ex.items(): print(' excl',k,len(vv),vv[:6])
    for nm in ('Foot','OwnOneDonors','ExtraCheap','InteriorDonors'):
        c=classes(nm,D[nm],B0); print(' set',nm,'germ-hits',len(c),'measure(rel)',float(measure(c)) if c else 0)
print('==== details')
for h0,B0 in ((Fraction(-1),Fraction(-206)),(Fraction(-2,3),Fraction(-110))):
    for nm in ('Foot','OwnOneDonors'):
        for S,C in D[nm]:
            x=B_cong_to_h3(S,C,B0)
            if x: print(h0,nm,'S=2^%d*3^%d'%(v(S,2),v(S,3)),'C=',C,'h3class',x)
    for nm,P in (('cheap',CHEAP),('splice',SPL)):
        print(h0,nm,'2-exps',sorted({v(m,2) for m,r in P}),'3-exps',sorted({v(m,3) for m,r in P}))
# img127 at h=-1: h=127+288t, Foot(146+512h)
h0=Fraction(-1); out=[]
for S,C in D['Foot']:
    a,b=v(S,2),v(S,3)
    if (C-two_adic(Fraction(-366),a))%(1<<a): continue
    # 146+512h = C mod 3^b -> h = (C-146)/512 mod 3^b ; also h=127 mod 9 (h = 1 mod 9)
    M=3**b; r=((C-146)*pow(512,-1,M))%M
    out.append((r,b,S,C))
print('img127 foot germ hits',len(out),out[:5])
balls=[]
for r,b,S,C in out:
    # intersect with h=1 mod 9
    j=max(b,2)
    for rr in range(r, 3**j, 3**b):
        if rr%9==1: balls.append((rr,j))
print('img127 measure',float(measure(balls)) if balls else 0)
print('==== exact')
F1=classes('Foot',D['Foot'],Fraction(-206))
mF=measure(F1); mI=measure(balls); mU=measure(F1+balls)
print('h=-1: Foot(Middle tier)',mF,'img127(Floor tier)',mI,'union',mU,float(mU), 'overlap',mF+mI-mU)
F2=classes('Foot',D['Foot'],Fraction(-110))
E2=[]
for nm,P in (('six',SIX),('cheap',CHEAP),('splice',SPL),('interior',INTR)):
    E2+=[x for m,r in P if (x:=h_cong_to_h3(m,r,Fraction(-2,3)))]
m0=measure(F2); m1=measure(F2,E2)
print('h=-2/3: Foot=Shield',m0,float(m0),'after Cheap/Splice',m1,float(m1))
for b in norm(F2):
    print('  ball',b,'survives measure',measure([b],E2))
