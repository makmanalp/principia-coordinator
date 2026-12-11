import json,sys,collections
rays=[tuple(r) for r in json.load(open(sys.argv[1]))]
T=lambda x: x//2 if x%2==0 else (3*x+1)//2
def orb(x,k=400):
    o=[x]
    for _ in range(k):
        x=T(x); o.append(x)
    return o
def rel(n,B):
    on=orb(n); s=set(on)
    r=[]
    if B in s: r.append('B in fwd(n) @%d'%on.index(B))
    if 9*B-1 in s: r.append('9B-1 in fwd(n) @%d'%on.index(9*B-1))
    if 4*B-1 in s: r.append('4B-1 in fwd(n) @%d'%on.index(4*B-1))
    oB=orb(B,120)
    if n in oB: r.append('n in fwd(B)')
    o9=orb(4*B-1,120)
    if n in o9[1:]: r.append('n in fwd(4B-1)')
    return tuple(x.split('@')[0].strip() for x in r)
c=collections.Counter(); ex={}
bad=0
for r in rays:
    if not (r[2]%144==10 and r[3]%144==0 and r[1]>0): bad+=1
    k=[rel(r[0]+r[1]*t, r[2]+r[3]*t) for t in (1,2,3,5)]
    key=k[0] if len(set(k))==1 else ('MIXED',)+tuple(set(k))
    c[key]+=1; ex.setdefault(key,r)
print('bad',bad)
for k,v in c.most_common(): print(v,k,ex[k])
# per-source coverage: group by (sourceBase,sourceStride)
g=collections.defaultdict(list)
for r in rays: g[(r[0],r[1])].append(r)
print('source classes',len(g))
nofwd=0;exs=[]
for key,rs in g.items():
    ok=False
    for r in rs:
        k=rel(r[0]+r[1]*3, r[2]+r[3]*3)
        if any('in fwd(n)' in x for x in k): ok=True
    if not ok: nofwd+=1; exs.append(key)
print('classes with no forward arm',nofwd,exs[:5])
