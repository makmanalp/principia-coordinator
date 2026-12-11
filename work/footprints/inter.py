import sys,json; sys.path.insert(0,'<repo>/work/footprints')
from lib2 import *
W='<repo>/work/'
print('direct cells',len(CELLS))
random.seed(7); N=int(sys.argv[1])
f1=[];f2=[]
for _ in range(N):
    h=2*random.getrandbits(150)
    if F1(h): f1.append(h)
    h=8*random.getrandbits(150)+7
    if F2(h): f2.append(h)
import collections
print('F1 share of even h',len(f1)/N,' F2 share of h=7mod8',len(f2)/N)
print('F2 tiers',collections.Counter(pexp(h) for h in f2))
# gate-free
gf=[l.split() for l in open(W+'row314-goober12/gf22.txt')]
gf=[(int(a[1]),int(a[2])) for a in gf]
gf2=[(d,r) for r,d in json.load(open(W+'row314-gatefree/cells23_h12.json'))]
def merged(h,d):
    B=parent(h); return Tk(B,d+5)==Tk(9*B-1,d+5)
for nm,cells in (('gf22',gf),('cells23_h12',gf2)):
    for fn,F in (('F1',f1),('F2',f2)):
        n=0
        for h in F:
            for d,r in cells:
                if h%(1<<d)==r:
                    assert merged(h,d); n+=1; break
        print(nm,fn,'gate-free members',n,'of',len(F))
# Dumdum7 pair: c=parent(2+16v) own-1, B=parent(1+9v)
def fam_a(hB):
    if hB%4!=3: return None
    s=(hB-3)//4; Xv=1796+2187*s+1; a=0
    while Xv%2==0: Xv//=2; a+=1
    return a if (3**a*Xv)%4==3 else None
def check7(v,a):
    B=parent(1+9*v); c=parent(2+16*v)
    assert 9*c==16*B+2 and Tk(c,8)==Tk(B,4) and Tk(9*c-1,a+13)==Tk(9*B-1,a+9)
n=0;why=collections.Counter()
for h in f1:
    if h%16!=2: continue
    why['form']+=1
    v=(h-2)//16; hB=1+9*v
    if hB%8!=7: why['helper not comp5']+=1; continue
    a=fam_a(hB)
    if a is None: why['not in proved family']+=1; continue
    check7(v,a)
    e=pexp(hB); why['helper price 2^%d'%e]+=1
    if e==0 and Open(hB): n+=1
print('D7 F1-reading: paid',n,'of',len(f1),dict(why))
n=0;why=collections.Counter()
for h in f2:
    if h%9!=1: continue
    why['form']+=1
    v=(h-1)//9; a=fam_a(h)
    if a is None: why['not in proved family']+=1; continue
    check7(v,a)
    ec=pexp(2+16*v); eb=pexp(h); why['caller 2^%d helper 2^%d'%(eb,ec)]+=1
    c=parent(2+16*v); B=parent(h)
    if (c<<ec) < (B<<eb): n+=1
print('D7 F2-reading: paid',n,'of',len(f2),dict(why))
# Dumdum6 book
book=json.load(open(W+'think-b428e2969f08/book.json'))
n=0;why=collections.Counter();used=collections.Counter()
for h in f2:
    for i,e in enumerate(book):
        if h%e['hmod']==e['h0']:
            t=(h-e['h0'])//e['hmod']; B=parent(h); c=e['c0']+e['cs']*t
            assert B==e['B0']+e['Bs']*t and Tk(B,e['iB'])==Tk(c,e['jc']) and Tk(9*B-1,e['k'])==Tk(9*c-1,e['l'])
            hc=(c-82)//288; ec=pexp(hc) if Open(hc) else 9999; eb=pexp(h)
            why['%s caller 2^%d helper 2^%s'%(e['cls'],eb,ec)]+=1
            if (c<<ec)<(B<<eb): n+=1; used[i]+=1
            break
print('D6 book on F2: paid',n,'of',len(f2),dict(why)); print('entries used',dict(used))
# reverse: own-1 caller c in F1, comp5 helper B
n=0;why=collections.Counter()
for h in f1:
    c=parent(h)
    for i,e in enumerate(book):
        if e['cls']=='o1' and (c-e['c0'])%e['cs']==0 and c>=e['c0']:
            t=(c-e['c0'])//e['cs']; hB=e['h0']+e['hmod']*t; B=parent(hB)
            eb=pexp(hB); why['helper 2^%d'%eb]+=1
            if (B<<eb)<(c<<30): n+=1
print('D6 book reversed on F1: paid',n,'of',len(f1),dict(why))
