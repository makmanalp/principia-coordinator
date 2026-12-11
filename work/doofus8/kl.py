# Karp-Luby estimate of R2 (Discounted H1 terminals) : sum-density, union density, attribution. Doofus8
import sys,json,collections,math,random,bisect
sys.path.insert(0,"<repo>/work/doofus8"); from r2lib import *
seed=int(sys.argv[1]); n=int(sys.argv[2]); nu=int(sys.argv[3])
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
for r,m,idx,a,s in rows: bycell[(r,m)].append((a,s))
tix=collections.defaultdict(lambda: collections.defaultdict(list))
for r,m,idx,a,s in rows: tix[s][a%s].append((a,r,m))
print('proposal classes',len(prop),'Z',Z,'distinct terminal moduli',len(tix),flush=True)
def resid(h):
    fl,md=classify(h)
    if not fl and not md: return None
    if h%32768==20871 or Six(h): return None
    if Extra(h,1 if fl else 2**65): return None
    return 'Floor:'+fl if fl else 'Middle:'+md
rcache={}
def residc(h):
    if h not in rcache: rcache[h]=resid(h)
    return rcache[h]
rnd=random.Random(seed)
acc=collections.Counter(); cellw=collections.Counter(); kindw=collections.Counter(); clsw=collections.Counter(); termw=collections.Counter(); ratio=collections.Counter()
usum=0.0;ucnt=0; msum=collections.Counter()
for k in range(n):
    i=bisect.bisect_left(cum,rnd.random()*Z); c,s=prop[min(i,len(prop)-1)]
    b=c+s*rnd.getrandbits(700); h=(b-82)//288; t=(h-7)//8
    mult=sum(1 for s2,R in pm.items() if b%s2 in R)
    kind=resid(h)
    acc['samples']+=1; acc['keepfrac']+= (1.0/mult if classify(h)!=(None,None) else 0)
    if not kind: continue
    ci=cell(t); r,m,idx,p0,p1=C[ci]; T=bycell[(r,m)]
    w=sum(576.0*m/s2 for a,s2 in T)
    acc['resid']+=1.0/mult; acc['W']+=w/mult
    cellw[(r,m,idx)]+=w/mult; kindw[kind]+=w/mult; clsw[(c,s)]+=w/mult
    v=(t-r)//m
    for a,s2 in T:
        ww=576.0*m/s2/mult
        termw[(r,m,idx,a,s2)]+=ww; ratio[round(math.log2(s2/(2304*m)))]+=ww
    if k<nu:
        # sample a terminal ∝ 1/s2, count multiplicity M(c)
        x=rnd.random()*w; 
        for a,s2 in T:
            x-=576.0*m/s2
            if x<=0: break
        cc=a+s2*v; M=0
        for s3,R in tix.items():
            for a3,r3,m3 in R.get(cc%s3,()):
                if cc>=a3:
                    t3=r3+m3*((cc-a3)//s3)
                    if residc(7+8*t3): M+=1
        assert M>=1
        usum+=w/mult/M; ucnt+=1; msum[min(M,6)]+=1
N=acc['samples']
print('n',N)
print('Keep share of comp-five callers: %.6f'%(Z*acc['keepfrac']/N))
print('Residual-envelope share of comp-five callers: %.6f'%(Z*acc['resid']/N))
print('R2 sum-density, share of H1 parents: %.6e'%(Z*acc['W']/N))
if ucnt: print('R2 union density (n=%d): %.6e ; multiplicity hist'%(ucnt,Z*usum/nu),sorted(msum.items()))
tot=acc['W']
print('by kind:',[(k,round(v/tot,4)) for k,v in kindw.most_common()])
print('by log2(c/B):',[(k,round(v/tot,4)) for k,v in sorted(ratio.items()) if v/tot>0.002])
json.dump(dict(Z=Z,N=N,acc=acc,cellw=[(list(k),v/tot) for k,v in cellw.most_common(300)],clsw=[(list(k),v/tot) for k,v in clsw.most_common(300)],termw=[(list(k),v/tot) for k,v in termw.most_common(400)],kind=kindw),open('kl_%d.json'%seed,'w'))
