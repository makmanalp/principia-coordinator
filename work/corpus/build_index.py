"""Build INDEX.jsonl, graph.tsv from snowball state + fetch status + extracted text.
Usage: build_index.py <snow.json> <fetch status tsv> <lib key map json>"""
import sys,json,os,re
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..'))  # repo root (the stage links principia/)
import extract
from principia import corpus_keys
st=json.load(open(sys.argv[1])); fs={}
for l in open(sys.argv[2]):
    p=l.rstrip('\n').split('\t'); fs[p[0]]=p[1]
OUT=sys.argv[4] if len(sys.argv)>4 else 'work/corpus/'  # prefix for INDEX.jsonl / graph.tsv outputs
lk=json.load(open(sys.argv[3])) if os.path.exists(sys.argv[3]) else {}
seedids={k for k,w in st['nodes'].items() if w['hop']==0}
EXC=re.compile(r'wielandt|perron|nonlocal dispersal',re.I)
nodes={k:w for k,w in st['nodes'].items() if not EXC.search((w['title'] or ''))}
print('excluded',len(st['nodes'])-len(nodes))
cnt={}
for a,b,_ in st['edges']:
    if a in nodes and b in nodes: cnt.setdefault(b,set()).add(a)
with open(OUT+'graph.tsv','w') as g:
    g.write('from\tto\trelation\n'); seen=set()
    for a,b,r in st['edges']:
        if a in nodes and b in nodes and (a,b) not in seen: seen.add((a,b)); g.write(f'{a}\t{b}\t{r}\n')
n=0
with open(OUT+'INDEX.jsonl','w') as f:
    for k,w in sorted(nodes.items(),key=lambda kv:(kv[1]['hop'],kv[1]['year'] or 0)):
        if corpus_keys.refuse(k,w.get('title'),'build_index.py') or ('oa' in w and corpus_keys.refuse(w['oa'],w.get('title'),'build_index.py')): continue
        venue=w.get('venue') or ''
        pre=bool(re.search(r'arxiv|zenodo|preprint|ssrn|hal|osf|researchgate|techrxiv',venue,re.I)) or (w.get('type') in ('preprint','dataset')) or (w.get('doi') or '').startswith('10.5281/zenodo') or (w.get('doi') or '').startswith('10.48550')
        refereed='preprint' if pre else ('y' if venue else 'n')
        au=corpus_keys.authors(k,w.get('authors'))
        cite=f"{', '.join(au[:4])+(' et al.' if len(au)>4 else '')} ({w.get('year')}) {w.get('title')}"+(f". {venue}" if venue else '')
        rec=dict(key=k,citation=cite,year=w.get('year'),refereed=refereed,
            ids={x:w[x] for x in ('arxiv','doi','oa') if w.get(x)},hop=w['hop'],seed=w['hop']==0,
            cited_by_count=w.get('cited'),seeds_citing_or_cited=len(cnt.get(k,[])),abstract=w.get('abstract') or '')
        if w.get('unreviewed'):  # Hexagon: keep its link and AI-provenance labels
            rec.update({x:w[x] for x in ('url','provenance','links','unreviewed') if x in w})
            rec['ids'].pop('oa',None)  # the node key is not an OpenAlex id
        status=fs.get(k,'')
        rec['fulltext']='y' if status.startswith('pdf') else 'n'
        rec['access']=status or ('library' if k in lk else 'not-attempted')
        tx=lk.get(k) or ''
        if tx and os.path.exists(tx):
            t=open(tx,errors='ignore').read(); rec['library_key']=os.path.basename(os.path.dirname(tx)); rec['fulltext']='y'
            rec['statements']=extract.statements(t); rec['constants']=extract.constants(t)
        else: rec['statements']=[];rec['constants']=[]
        f.write(json.dumps(rec,ensure_ascii=False)+'\n'); n+=1
print(n)
