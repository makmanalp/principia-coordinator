import json,itertools,sys
from collections import defaultdict
sys.setrecursionlimit(10000)
certs=json.load(open('certs.json')); edges=json.load(open('edges.json'))
n=len(certs); adj=defaultdict(set); unc=set()
for i in range(n):
    for g in edges[i]:
        for ys,v in g['targets']:
            for y in ys:
                if isinstance(y,str):
                    if y.startswith('uncovered'): unc.add(i)
                else: adj[i].add(y)
R=[i for i in range(n) if certs[i]['kind']=='314']
def cyc_through(U):
    # does some u in U reach itself, with 314 certs outside U as sinks?
    res={}
    for u in U:
        seen=set(); st=list(adj[u]); hit=False; touched_unc=u in unc
        while st:
            x=st.pop()
            if x==u: hit=True;break
            if x in seen: continue
            seen.add(x)
            if certs[x]['kind']=='314' and x not in U: continue
            if x in unc: touched_unc=True
            st.extend(adj[x])
        res[certs[u]['name']]=(hit,touched_unc)
    return res
for r in R: print(cyc_through([r]))
ok=[]
for k in range(1,8):
    for U in itertools.combinations(R,k):
        res=cyc_through(list(U))
        if not any(h for h,_ in res.values()): ok.append([certs[u]['name'] for u in U])
print('acyclic upper sets:',ok)
