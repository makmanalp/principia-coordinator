import json,itertools
from collections import defaultdict,Counter
certs=json.load(open('certs.json')); edges=json.load(open('edges.json'))
n=len(certs); adj=defaultdict(set); unc=defaultdict(int)
for i in range(n):
    for g in edges[i]:
        for ys,v in g['targets']:
            for y in ys:
                if isinstance(y,str):
                    if y.startswith('uncovered'): unc[i]+=1
                else: adj[i].add(y)
R=[i for i in range(n) if certs[i]['kind']=='314']
def reach314(start_set):
    seen=set(); st=list(start_set); out=set()
    while st:
        x=st.pop()
        if x in seen: continue
        seen.add(x)
        if certs[x]['kind']=='314': out.add(x); continue
        st.extend(adj[x])
    return out,seen
Q={}
for r in R:
    out,seen=reach314(adj[r]); Q[r]=out
    print(certs[r]['name'],'->',sorted(certs[y]['name'] for y in out),' non-314 certs in closure:',len(seen)-len(out))
# per 314 cert: gates whose closure avoids all 314 certs
for r in R:
    good=0
    for g in edges[r]:
        tg=set()
        ok=True
        for ys,v in g['targets']:
            for y in ys:
                if isinstance(y,str): ok=ok and y.startswith('closed')
                else: tg.add(y)
        out,_=reach314(tg)
        if ok and not out: good+=1
    print(certs[r]['name'],'gates',len(edges[r]),'314-free below:',good)
# leaves (non-314) with no 314 in closure
free=Counter(); tot=Counter()
for i in range(n):
    if certs[i]['kind']=='314': continue
    tot[certs[i]['kind']]+=1
    out,_=reach314(adj[i])
    if not out: free[certs[i]['kind']]+=1
print('non-314 certs whose closure reaches no 314 cert:',dict(free),'of',dict(tot))
# direct 314 gates by 314 class, from each kind
dc=Counter()
for i in range(n):
    if certs[i]['kind']=='314': continue
    for g in edges[i]:
        for ys,v in g['targets']:
            for y in ys:
                if not isinstance(y,str) and certs[y]['kind']=='314': dc[(certs[i]['kind'],certs[y]['name'])]+=1
for k in sorted(dc): print(k,dc[k])
