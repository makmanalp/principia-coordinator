# One-hop replacement search on Foot subclasses. Dunce11.  usage: search.py node D maxsubs
import json,sys,math,collections,time
from math import gcd
S='<scratch>/'
KC=json.load(open(S+'d8kc.json')); G=json.load(open(S+'d8graph.json')); D0=json.load(open(S+'g20/data.json'))
H=G['H'];N=G['N'];C=G['C']
SUBS=json.load(open('subs.json'))
def v(n,p):
    e=0
    while n and n%p==0: n//=p; e+=1
    return e
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def endpoint(f,j):
    c,s=f; assert s%(1<<j)==0
    m=1
    for _ in range(j):
        if c%2: m*=3
        c=T(c)
    return (c,m*(s>>j))
def full(f): return endpoint(f,v(f[1],2))
def upper(f): return (9*f[0]-1,9*f[1])
# class tables
foot=collections.defaultdict(set)
for bk in D0['Row314FootRank.CompanionBook']:
    for c,s in bk[1]: foot[s].add(c%s)
floor={}
for key in ['ji','ds','vl','leg','cal','img']:
    for c,s in KC[key]: floor.setdefault(s,{}).setdefault(c%s,key)
def cls(X):
    c,s=X
    if c%2304==2098 and s%2304==0:
        for S_,R in floor.items():
            if s%S_==0 and c%S_ in R: return 'F5:'+R[c%S_]
        for S_,R in foot.items():
            if s%S_==0 and c%S_ in R: return 'M5'
        return '5'
    if c%576==82 and s%576==0:
        for S_,R in foot.items():
            if s%S_==0 and c%S_ in R: return 'Foot1'
        return '1'
    return None
nd=int(sys.argv[1]); DEPTH=int(sys.argv[2]); MAXS=int(sys.argv[3])
node=N[nd]; b0,M=SUBS[str(nd)]['cell']
subs=[x for x in SUBS[str(nd)]['subs'] if 'foot' in x[2]]
subs.sort(key=lambda x:x[1])
res=[]; t0=time.time()
for (f0,MF,kinds) in subs[:MAXS]:
    F=(f0,MF); a=v(MF,2); u0=(f0-b0)//M; st=MF//M
    assert b0+M*u0==f0
    P0=endpoint(F,a)
    # old path on F
    run=endpoint(F,node['clock']) ; targets={}
    rs=[]
    for k,(g,j,back,prior) in enumerate(node['edges']):
        gF=(g[0]+g[1]*u0,g[1]*st)
        en=endpoint(upper(gF) if back else gF,j); assert en==run,(k,en,run)
        run=endpoint(gF if back else upper(gF),j)
        targets.setdefault(full(run),k+1); rs.append(gF)
    EU=full(upper(F)); assert full(run)==EU
    targets[EU]=len(node['edges'])   # final
    c1=rs[0]
    info=dict(F=F,a=a,c1=c1,c1cls=cls(c1),nodes=0,cheap=collections.Counter(),hits=[])
    stack=[(P0,0)]
    lim=F[1]<<70
    while stack:
        (c,s),d=stack.pop()
        info['nodes']+=1
        if d>0 and s%576==0:
            cand=[]
            if c%288==82: cand.append(((c,s),False))
            if c%2592==737 and s%5184==0: cand.append((((c+1)//9,s//9),True))
            for X,back in cand:
                k=cls(X)
                if k is None: continue
                j=v(X[1],2)
                ex=endpoint(X if back else upper(X),j)
                tg=targets.get(ex)
                if k in('Foot1','M5') or k.startswith('F5'): info['cheap'][k]+=1
                if tg is not None or k.startswith('F5') or k=='Foot1':
                    if X!=c1 and X!=F: info['hits'].append((X,back,j,k,tg,ex))
        if d<DEPTH and s<lim:
            stack.append(((2*c,2*s),d+1))
            if c%3==2 and s%3==0: stack.append((((2*c-1)//3,2*s//3),d+1))
    res.append(info)
    th=[h for h in info['hits'] if h[4] is not None]
    print('F=%d+2^%d*3^%d z  c1 %s  tree %d  cheap %s  cheap-hits %d target-hits %d  [%.0fs]'%(f0,a,v(MF,3),info['c1cls'],info['nodes'],dict(info['cheap']),len(info['hits'])-len(th),len(th),time.time()-t0),flush=True)
    for X,back,j,k,tg,ex in th: print('    TARGET k=%d: X=%d+2^%d*3^%d z back=%s cls=%s  log2(X/B slope)=%.1f'%(tg,X[0],j,v(X[1],3),back,k,math.log2(X[1]/MF)),flush=True)
json.dump([dict(F=i['F'],a=i['a'],c1=i['c1'],c1cls=i['c1cls'],nodes=i['nodes'],cheap=dict(i['cheap']),hits=i['hits']) for i in res],open('res_%d_%d.json'%(nd,DEPTH),'w'))
