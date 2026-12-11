# exact replay of generic-point helper cells: reads CELL lines for a given out file
import sys,random,math
sys.path.insert(0,'<repo>/work/footprints')
from lib import *
random.seed(5)
def v(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e
def gate(c):
    best=None
    for I,nm in ((XC,'ExtraCheap'),(INT,'InteriorDonors')):
        for s,cs in I.items():
            if c%s in cs and (best is None or s<best[0]): best=(s,c%s,nm)
    return best
fn=sys.argv[1]; par=sys.argv[2]; cap=65 if par=='odd' else 30
H={}
for line in open(fn):
    w=line.split()
    if w[0]=='SAMPLE': H[int(w[1])]=int(w[3])
    if w[0]=='CELL' and 'LOW' in line and 'c5' in line and 'special' not in line:
        smp=int(w[1]); c=int(w[3]); k=int(w[5]); m=int(w[7]); m2=int(w[8]); a=int(w[10]); b=int(w[11])
        PEND=(smp,c,k,m,m2,a,b)
        H.setdefault('cells',[]).append(PEND)
for smp,c,k,m,m2,a,b in H.get('cells',[]):
    h=H[smp] if smp in H else None
    if h is None: continue
    B=parent(h); S,C,nm=gate(c)
    ke=max(k,v(S,2)-5-a,0); J=max(0,-b-2, v(S,3)-2-b)
    M=2**ke*3**J; hmin=h%M
    bad=0; N=3000; fam=0
    for i in range(N):
        t=random.randrange(0,2**random.choice([4,60,400])) if i else 0
        hh=hmin+M*t; d=hh-h
        num=288*d*2**max(a,0)*3**max(b,0); den=2**max(-a,0)*3**max(-b,0)
        if num%den: bad+=1; continue
        cc=c+num//den; BB=parent(hh)
        ok= cc>0 and cc%2304==2098 and cc%S==C and ((cc-82)//288)%32768!=20871 and cc<2**cap*BB
        ok= ok and Tk(cc,m+a)==Tk(BB,m) and Tk(9*cc-1,m2+a)==Tk(9*BB-1,m2)
        bad+= not ok
        fam+= (F2(hh) if par=='odd' else F1(hh))
    print('h mod 2^%d 3^%d = %d'%(ke,J,hmin),'| helper c0 at h:',c,'| lambda=2^%d 3^%d (2^%.2f)'%(a,b,a+b*math.log2(3)),'| clocks B:%d c:%d ; 9B-1:%d 9c-1:%d'%(m,m+a,m2,m2+a),'| gate',nm,'S=2^%d 3^%d'%(v(S,2),v(S,3)),'| replay failures',bad,'/',N,'| caller-family members in replay',fam)
