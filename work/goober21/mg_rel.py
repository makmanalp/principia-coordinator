# Goober21: share of the R2 envelope E2 (Doofus8, n-a6c370663c) removed by rank-independent Merged, by clock.
# Merged(n) at clock<=N : exists k<=N with T^k(n)=T^k(9n-1).  Tested for the caller B (kills Residual -> terminal not Discounted)
# and for the terminal c itself (Paid W for the Discounted point).
import sys,json,collections,random,bisect
from fractions import Fraction as F
sys.path.insert(0,"<repo>/work/doofus8"); from r2lib import *
seed=int(sys.argv[1]); n=int(sys.argv[2]); BITS=int(sys.argv[3]); CAP=int(sys.argv[4])
KC=json.load(open(S+'d8kc.json'))
prop=set()
for k in ['foot','img','leg','ji','ds','vl','cal']:
    for c,s in KC[k]: prop.add((c,s))
prop=sorted(prop,key=lambda x:(x[1],x[0]))
pm=collections.defaultdict(set)
for c,s in prop: pm[s].add(c)
cum=[];z=0.0
for c,s in prop: z+=2304.0/s; cum.append(z)
Z=z
rows=json.load(open(S+'d8rows.json'))
bycell=collections.defaultdict(list)
for r,m,idx,a,s in rows:
    fr=F(s,2304*m); p,q=fr.numerator,fr.denominator; k=q*a-p*(2098+2304*r)
    bycell[(r,m)].append((a,s,576.0*m/s,(p,q,k)))
for k in bycell: bycell[k].sort(key=lambda x:-x[2])
def resid(h):
    fl,md=classify(h)
    if not fl and not md: return None
    if h%32768==20871 or Six(h): return None
    if Extra(h,1 if fl else 2**65): return None
    return 'F' if fl else 'M'
def mclock(x):
    """least k with T^k(x)=T^k(9x-1), or None"""
    y=9*x-1; k=0
    while x!=y:
        if x<=2 and y<=2: return None
        x = x>>1 if not x&1 else (3*x+1)>>1
        y = y>>1 if not y&1 else (3*y+1)>>1
        k+=1
        if k>CAP: return None
    return k
TH=[16,20,24,28,32,40,48,64,100,200,400,10**9]
def bucket(k): 
    if k is None: return len(TH)
    return next(i for i,t in enumerate(TH) if k<=t)
R1=(16,9,2); R2=(8,1,2)
rnd=random.Random(seed)
tot=0.0; fam=collections.Counter(); relT=collections.Counter(); relM=collections.Counter(); relK=collections.defaultdict(collections.Counter); relCell=collections.defaultdict(set)
accB=[0.0]*(len(TH)+1)       # all E2 mass by caller-merge clock bucket
accC={f:[0.0]*(len(TH)+1) for f in ('r1','r2','other')}
accU={f:[0.0]*(len(TH)+1) for f in ('r1','r2','other')}  # min(clockB, clockC)
nres=0; ex=[]
for it in range(n):
    i=bisect.bisect_left(cum,rnd.random()*Z); c0,s0=prop[min(i,len(prop)-1)]
    b=c0+s0*rnd.getrandbits(BITS); h=(b-82)//288; t=(h-7)//8
    if not resid(h): continue
    mult=sum(1 for s2,R in pm.items() if b%s2 in R)
    ci=cell(t); r,m,idx,p0,p1=C[ci]; Tm=bycell[(r,m)]; v=(t-r)//m; nres+=1
    kb=mclock(b); bb=bucket(kb)
    wsum=sum(x[2] for x in Tm); done=0.0
    for a,s2,w,rel in Tm:
        f='r1' if rel==R1 else 'r2' if rel==R2 else 'other'
        wt=w/mult; tot+=wt; fam[f]+=wt; accB[bb]+=wt
        if f=='other' and done>0.98*wsum: 
            accC[f][len(TH)]+=wt; accU[f][bb]+=wt; done+=w; continue   # tail terminals untested (counted unmerged)
        done+=w
        cc=a+s2*v; kc=mclock(cc); bc=bucket(kc)
        accC[f][bc]+=wt; accU[f][min(bb,bc)]+=wt; relT[rel]+=wt; relM[rel]+=wt*(kc is not None); relK[rel][kc]+=wt*(kc is not None); relCell[rel].add((r,m,cc%(1<<(kc-4)) if kc else 0, kc))
        if f!='other' and kc is not None and kc<=32 and len(ex)<40: ex.append((f,h,cc,kc))
    if it%2000==0: print('..',it,nres,file=sys.stderr,flush=True)
def cumline(acc,den):
    o=[];z=0
    for i in range(len(TH)): z+=acc[i]; o.append('%.4f'%(z/den))
    return ' '.join(o)
print('samples',n,'resid',nres,'E2 sum-density %.5e'%(Z*tot/n))
print('family shares',{k:round(v/tot,4) for k,v in fam.items()})
print('thresholds',TH)
print('caller Merged(B), share of all E2:',cumline(accB,tot))
for f in ('r1','r2','other'):
    print(f,'terminal Merged(c), share of family:',cumline(accC[f],fam[f]))
    print(f,'either,              share of family:',cumline(accU[f],fam[f]))
allU=[sum(accU[f][i] for f in accU) for i in range(len(TH)+1)]
print('ALL either, share of E2:',cumline(allU,tot))
json.dump(dict(TH=TH,accB=accB,accC=accC,accU=accU,fam=fam,tot=tot,ex=ex),open('mg_%d.json'%seed,'w'))
for e in ex[:12]: print(e)
print('--- per relation, terminal Merged at clock<=CAP')
for rel,w in relM.most_common(12):
    print(rel,'rel share of E2 %.4f'%(relT[rel]/tot),'merged frac of rel %.4f'%(w/relT[rel]),'merged share of E2 %.5f'%(w/tot),'clocks',sorted((k,round(v/tot,5)) for k,v in relK[rel].items() if k)[:6],'distinct (cell, c mod 2^(j-4)) classes',len({x for x in relCell[rel] if x[3]}))
    ex=sorted({x for x in relCell[rel] if x[3]},key=lambda x:x[3])[:3]; print('    e.g.',ex)
