#!/usr/bin/env python3
"""Note-influence author score. (a) mali notes -> authors cited (surname word match, arXiv/zenodo id match);
(b) weight = 1 + indegree from OTHER notes (any author, distinct); (c) x2 bonus for new-direction notes.
Output notew.tsv: author, score, top notes."""
import re, glob, json, math, collections
R='<repo>/'
notes={}
for f in glob.glob(R+'log/notes_cache/*.md'):
    t=open(f).read()
    for p in re.split(r'(?=<a id="n-[0-9a-f]+"></a>)',t):
        m=re.match(r'<a id="(n-[0-9a-f]+)"></a>\*(.*?)\*',p)
        if m:
            h=re.findall(r'\n?## (.*)',t[max(0,t.find(p)-300):t.find(p)+1])
            title=h[-1] if h else ''
            notes[m.group(1)]=dict(meta=m.group(2),text=p,title=title)
auth=lambda n: re.search(r'@(\S+)',notes[n]['meta']).group(1) if re.search(r'@(\S+)',notes[n]['meta']) else '?'
indeg=collections.Counter()
for i,n in notes.items():
    for j in set(re.findall(r'n-[0-9a-f]{10}',n['text'])):
        if j!=i and j in notes: indeg[j]+=1
NEW=['n-28cdc08346','n-1971837c92','n-5899ec0961','n-8f54b86d82','n-0d64d9786b','n-864fbe9298']
KW=re.compile(r'finite.certif|equal.time|unequal.time|pair coalescence|coefficient.blind|null.?set|tile|E8|consecutive',re.I)
mali=[i for i in notes if auth(i)=='mali']
w={}
for i in mali:
    t=notes[i]
    b=2.0 if (i in NEW or KW.search(t['title'])) else 1.0
    w[i]=(1+indeg[i])*b
rs=[json.loads(l) for l in open(R+'work/corpus/INDEX.jsonl')]
LIST1='lagarias applegate yolcu heule aaronson zantema endrullis barina bařina hercher krasikov monks andaloro tao kontorovich wirsching sultanow petojević petojevic tamura konieczny'.split()
cands=collections.defaultdict(lambda:[0,[]])
ids=collections.defaultdict(set)
for r in rs:
    au=[a.strip().replace(' et al.','') for a in re.match(r'(.*?) \(\d{4}\)',r['citation']).group(1).split(',')] if re.match(r'(.*?) \(\d{4}\)',r['citation']) else []
    ii=r['ids'] if isinstance(r['ids'],dict) else {}
    for a in au: 
        for k in (ii.get('arxiv'),ii.get('doi')):
            if k: ids[a].add(str(k).lower().replace('10.5281/zenodo.','zenodo.'))
for a,idset in ids.items():
    s=a.split()[-1] if a.split() else ''
    if len(s)<3 or any(x in a.lower() for x in LIST1): continue
    for i in mali:
        txt=notes[i]['text']; low=txt.lower()
        hit=bool(re.search(r'\b'+re.escape(s)+r'\b',txt)) or any(k in low for k in idset if len(k)>6)
        if hit:
            cands[a][0]+=w[i]; cands[a][1].append((w[i],i))
rows=sorted(((v[0],a,sorted(v[1],reverse=True)[:3],len(v[1])) for a,v in cands.items()),reverse=True)
print('score\tauthor\tnnotes\ttop notes (weight:id:title)')
for s,a,top,n in rows[:120]:
    print(f'{s:.0f}\t{a}\t{n}\t'+' | '.join(f'{x:.0f}:{i}:{notes[i]["title"][:55]}' for x,i in top))
print('# mali notes',len(mali),'weights top:',sorted(w.items(),key=lambda x:-x[1])[:8])
