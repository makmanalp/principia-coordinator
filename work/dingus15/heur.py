import json, math
from collections import Counter, defaultdict
D=json.load(open('<repo>/work/footprints/donors.json'))
def v(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e
LOW=D['ExtraCheap']+D['InteriorDonors']
cls=set()
for S,C in LOW:
    a=v(S,2); b=v(S,3); r2=C%(1<<a); r3=C%(3**b)
    if a<8:
        continue_ = True
        # refine to mod 256 with c=50 mod 256
        if 50%(1<<a)!=r2: continue
        a=8; r2=50
    elif r2%256!=50: continue
    # companion five: c = 2098 mod 2304 -> c = 1 mod 9
    if b>=2 and r3%9!=1: continue
    if b<2:
        # refine: c=1 mod 9
        if 1%(3**b)!=r3: continue
        b=2; r3=1
    cls.add((a,r2,b,r3))
cls=sorted(cls)
print('classes',len(cls), 'sum 2^-A 3^-b', sum(2.0**-a*3.0**-b for a,_,b,_ in cls))
print('hist A',sorted(Counter(a for a,_,_,_ in cls).items()))
print('hist b',sorted(Counter(b for _,_,b,_ in cls).items()))
json.dump(cls,open('classes.json','w'))
def prefix(x,A):
    e=0
    for i in range(A):
        if x%2==0: e+=1; x//=2
        else: x=(3*x+1)//2
    return e
# integer tails: nodes x*<0 integer, !=2 mod 3, with E2 halvings to -1 (first entry)
EMAX=26
I=[0]*(EMAX+1)
level=[-1]
for E2 in range(1,EMAX+1):
    new=[]
    for x in level:
        y=2*x
        # y and its odd-preimage chain
        while True:
            new.append(y)
            if y%3==2: y=(2*y-1)//3
            else: break
    level=new
    I[E2]=sum(1 for x in level if x%3!=2)
    if len(level)>3_000_000: EMAX=E2; break
print('I',I[:EMAX+1])
# heuristic sum
def lC(n,k):
    if k<0 or k>n: return -1e300
    return (math.lgamma(n+1)-math.lgamma(k+1)-math.lgamma(n-k+1))
def total(typ, OM=1500):
    tot=0.0; byd=defaultdict(float)
    grp=Counter()
    for a,r2,b,r3 in cls:
        x=r2 if typ==0 else (9*r2-1)%(1<<a)
        Ep=prefix(x,a); Op=a-Ep
        grp[(Ep,Op,b)]+=1
    print(' groups',len(grp),'min Ep',min(g[0] for g in grp),'min Op',min(g[1] for g in grp))
    l3=math.log(3)
    for (Ep,Op,b),cnt in grp.items():
        for Om in range(0,OM):
            dx=Op+Om+1
            if typ==0: s=dx+2; Ecap=10; wexp=dx+b
            else: s=dx+4; Ecap=12; wexp=dx+2+b
            Emax=Ecap+math.ceil(s*math.log2(1.5))-1
            for E2 in range(1,EMAX+1):
                if I[E2]==0: continue
                n=Emax-Ep-E2
                if n<0: break
                t=cnt*math.exp(lC(n+Om+1,Om+1)+math.log(I[E2])-wexp*l3)
                tot+=t; byd[dx]+=t
    return tot,byd
for typ in (0,1):
    t,byd=total(typ)
    print('type',typ,'M=',t,'S_heur=1.5M=',1.5*t)
    ks=sorted(byd)
    print(' by d (cumulative 1.5M):',[(d,'%.3g'%(1.5*sum(byd[x] for x in ks if x<=d))) for d in ks if d in (8,10,12,14,16,18,20,25,30,40,60,100,200,400,600,1000,1500)])
