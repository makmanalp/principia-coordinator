"""Citation snowball over OpenAlex. Relevance rule (work/corpus/corerx.py; title or abstract, case-insens):
collatz | 3x+1 | 3n+1 | syracuse (conjecture/problem/function/map/sequence) | hailstone | 'generalized collatz' |
'(3x' | wirsching | terras | 'qx+r' | 'ax+b problem'-style Collatz-type maps | 'dynamics of the 3x'.
Usage: snow.py hop1 | hop2 | hop3 [--since YYYY-MM-DD]
hop3 --since D: expand only nodes first seen on/after D (added.tsv, written by fresh.py), any year; --dry-run lists them and exits."""
import sys,json,collections,os
sys.path.insert(0,'work/corpus')
import oa,snow_new
SP='work/corpus/'  # snowball state lives in the repo (local only; pubsync excludes snow.json)
from corerx import rel  # the core filter, one place (work/corpus/corerx.py)
POOL=SP+'fringe_pool.jsonl'  # works a hop returned that FAIL the core filter: fringe candidates (principia/fringe.py), never expanded
_pool=[]
def pool(s,core,d):
    _pool.append({'oa':s['oa'],'core':core,'dir':d,'meta':{k:v for k,v in s.items() if k!='refs'}})
def core_nodes(): return {o:w for o,w in nodes.items() if w.get('tier','core')!='fringe'}  # fringe records are never hop-expanded
seed=json.load(open(SP+'seed.json'))
seedids={w['oa'] for w in seed}
S=SP+'snow.json'
st=json.load(open(S)) if os.path.exists(S) else {'nodes':{},'edges':[],'done':[]}
nodes,edges,done=st['nodes'],st['edges'],set(st['done'])
for w in seed: nodes.setdefault(w['oa'],dict(w,hop=0))
def save():
    st['done']=sorted(done); json.dump(st,open(S,'w'))
    if _pool:
        with open(POOL,'a') as f: f.write(''.join(json.dumps(r,ensure_ascii=False)+'\n' for r in _pool))
        _pool.clear()
def add(w,hop,fr,rel_):
    s=oa.short(w)
    if not rel(s): pool(s,fr,'cited-by' if rel_=='cites' else 'cites'); return
    nodes.setdefault(s['oa'],dict(s,hop=hop))
    edges.append((fr,s['oa'],rel_) if rel_=='cites' else (s['oa'],fr,'cites'))
def refs_of(oid,hop):
    r=nodes[oid]['refs']
    for i in range(0,len(r),50):
        res=oa.works('openalex_id:'+'|'.join(r[i:i+50]),per=50)
        for w in res.get('results',[]):
            add(w,hop,oid,'cites')
def cites_of(oid,hop,cap=600):
    for p in range(1,cap//200+1):
        res=oa.works('cites:'+oid,per=200,page=p)
        rs=res.get('results',[])
        for w in rs:
            s=oa.short(w)
            if rel(s):
                nodes.setdefault(s['oa'],dict(s,hop=hop)); edges.append((s['oa'],oid,'cites'))
            else: pool(s,oid,'cites')
        if len(rs)<200: break
mode=sys.argv[1]
if mode=='hop1':
    for k,oid in enumerate(sorted(seedids)):
        if 'h1:'+oid in done: continue
        refs_of(oid,1); cites_of(oid,1); done.add('h1:'+oid); save()
        print(k,len(nodes),len(edges),flush=True)
elif mode=='hop3':
    # one more hop from every 2025-2026 node (refs + citing works), skipping ones already expanded at hop1/hop2
    if '--since' in sys.argv:
        since=sys.argv[sys.argv.index('--since')+1]
        cand=snow_new.new_candidates(core_nodes(),done,snow_new.load_added(SP+'added.tsv'),since)
        if '--dry-run' in sys.argv: print(len(cand),'new-node hop3 candidates since',since); print('\n'.join(cand[:50])); sys.exit(0)
    else: cand=[o for o,w in core_nodes().items() if o.startswith('W') and (w['year'] or 0)>=2025 and 'h1:'+o not in done and 'h2:'+o not in done]
    print(len(cand),'hop3 candidates',flush=True)
    for k,oid in enumerate(cand):
        if 'h3:'+oid in done: continue
        refs_of(oid,3); cites_of(oid,3,400); done.add('h3:'+oid); save()
        print(k,len(nodes),len(edges),flush=True)
else:
    cnt=collections.Counter()
    for a,b,_ in edges:
        cnt[a]+=1;cnt[b]+=1
    cand=[o for o,w in core_nodes().items() if w['hop']==1 and ((w['year'] or 0)>=2015 or cnt[o]>=2)]
    print(len(cand),'hop2 candidates',flush=True)
    for k,oid in enumerate(cand):
        if 'h2:'+oid in done: continue
        refs_of(oid,2); cites_of(oid,2,400); done.add('h2:'+oid); save()
        print(k,len(nodes),len(edges),flush=True)
save()
