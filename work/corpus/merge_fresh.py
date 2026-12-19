"""Merge fresh.py candidates into snow.json (hop 4 = found by direct search, not by citation). Resolves OpenAlex by DOI where it can
(gets pdf link, refs); else a synthetic key (ax:/doi:/hal:) with the source's own metadata. Usage: merge_fresh.py <fresh.json> <snow.json>"""
import sys,json,re
sys.path.insert(0,'work/corpus'); sys.path.insert(0,'.')
import oa
C=json.load(open(sys.argv[1])); st=json.load(open(sys.argv[2])); nodes=st['nodes']
norm=lambda t:re.sub(r'[^a-z0-9]','',(t or '').lower())[:60]
seen={norm(w['title']) for w in nodes.values()}; uniq={}
for k,c in sorted(C.items(),key=lambda kv:-len(kv[1]['abstract'])):
    if norm(c['title']) in seen: continue
    seen.add(norm(c['title'])); uniq[k]=c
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
    if k in res and res[k]['oa'] not in nodes:
        s=res[k]
        if not s['abstract']: s['abstract']=c['abstract']
        if not s['arxiv']: s['arxiv']=c['arxiv']
        nodes[s['oa']]=dict(s,hop=4); n_oa+=1
    elif k not in res:
        nodes[k]=dict(oa=k,title=c['title'],year=c['year'],doi=c['doi'],arxiv=c['arxiv'],authors=c['authors'],venue=c['venue'],type='preprint',cited=0,
            pdf='',oa_url=c.get('url',''),is_oa=True,abstract=c['abstract'],refs=[],hop=4)
print('openalex-resolved',n_oa,'synthetic',len(uniq)-len(res))
json.dump(st,open(sys.argv[2],'w'))
