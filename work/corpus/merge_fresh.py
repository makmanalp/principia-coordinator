"""Merge fresh.py candidates into snow.json (hop 4 = found by direct search, not by citation). Resolves OpenAlex by DOI where it can
(gets pdf link, refs); else a synthetic key (ax:/doi:/hal:) with the source's own metadata. Usage: merge_fresh.py <fresh.json> <snow.json>"""
import sys,json,re
from pathlib import Path
sys.path.insert(0,'work/corpus'); sys.path.insert(0,'.')
import oa
from principia import corpus_keys, hexagon
C=json.loads(Path(sys.argv[1]).read_text()); st=json.loads(Path(sys.argv[2]).read_text()); nodes=st['nodes']
norm=lambda t:re.sub(r'[^a-z0-9]','',(t or '').lower())[:60]
seen={norm(w['title']) for w in nodes.values()}; uniq={}
# a Hexagon paper is not a duplicate of the supplement titled after it
plain={norm(w['title']) for w in nodes.values() if not hexagon.supplement_base(w['title'])}
for k,c in sorted(C.items(),key=lambda kv:-len(kv[1]['abstract'])):
    if norm(c['title']) in (plain if c.get('src')=='hex' else seen): continue
    seen.add(norm(c['title'])); plain.add(norm(c['title'])); uniq[k]=c
print(len(C),'->',len(uniq),'after title dedupe')
def dk(c): return c['doi'] or ('10.48550/arxiv.'+c['arxiv'] if c['arxiv'] else '')
res={}
ks=[k for k in uniq if dk(uniq[k])]
for i in range(0,len(ks),40):
    chunk=ks[i:i+40]
    r=oa.works('doi:'+'|'.join('https://doi.org/'+dk(uniq[k]) for k in chunk),per=50)
    for w in r.get('results',[]):
        s=oa.short(w)
        for k in chunk:
            if dk(uniq[k]).lower()==s['doi'].lower(): res[k]=s
n_oa=0
for k,c in uniq.items():
    if corpus_keys.refuse(k,c['title'],'merge_fresh.py'): continue
    if k in res and res[k]['oa'] not in nodes:
        s=res[k]
        if not s['abstract']: s['abstract']=c['abstract']
        if not s['arxiv']: s['arxiv']=c['arxiv']
        nodes[s['oa']]=dict(s,hop=4); n_oa+=1
    elif k not in res:
        nodes[k]=dict(oa=k,title=c['title'],year=c['year'],doi=c['doi'],arxiv=c['arxiv'],authors=c['authors'],venue=c['venue'],type='preprint',cited=0,
            pdf='',oa_url=c.get('url',''),is_oa=True,abstract=c['abstract'],refs=[],hop=4)
    if c.get('src')=='hex' and k in nodes:  # labels as `lit hex` shows them; never peer reviewed
        nodes[k].update(url=c['url'],provenance=c['provenance'],links=c['links'],unreviewed=True)
print('openalex-resolved',n_oa,'synthetic',len(uniq)-len(res))
Path(sys.argv[2]).write_text(json.dumps(st))
