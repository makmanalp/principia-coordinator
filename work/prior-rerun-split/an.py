import json,re,collections
from pathlib import Path
R=json.load(open('ab.json'))
md=Path('../results/RESULTS.md').read_text()
sw=Path('../hexagon-audit/sweep/results.tsv').read_text()+Path('../hexagon-audit/SWEEP-hexagon.md').read_text()
blocks={b.split()[0]:b for b in re.split(r'(?m)^### ',md)[1:]}
key=lambda h:h['work'] or h['parent']
g=collections.defaultdict(list)
for r in R:
    if r['set']!='known': g[(r['set'],r['sid'])].append(r)
new={};kidseen=0;childslots=0;slots=0;lost=0;anykid=set();changed=0
for k,rs in g.items():
    off={key(h) for r in rs for h in r['off'][:10]}|{h['parent'] for r in rs for h in r['off'][:10]}
    on={key(h) for r in rs for h in r['on'][:10]}|{h['parent'] for r in rs for h in r['on'][:10]}
    lost+=len({key(h) for r in rs for h in r['off'][:10]}-on)
    seenkid=set()
    for r in rs:
        for i,h in enumerate(r['on'][:10],1):
            slots+=1
            if '#' in h['id']: childslots+=1; anykid.add(k)
            if key(h) not in off and h['parent'] not in off:
                d=new.setdefault((k,key(h)),dict(h,rank=i,tool=r['tool'],q=r['q']))
                if i<d['rank']: d.update(h,rank=i,tool=r['tool'],q=r['q'])
            elif '#' in h['id'] and h['id'] not in seenkid and not any(x['id']==h['id'] for y in rs for x in y['off'][:10]):
                seenkid.add(h['id']);kidseen+=1
for (k,w),d in new.items():
    txt=blocks.get(k[1],'') if k[0]=='results' else sw
    ids=[d['id'],d['parent'],d['id'].split(':',1)[-1],d['parent'].split(':',1)[-1]]
    d['credited']=any(i and len(i)>5 and i in txt for i in ids)
    d['child']='#' in d['id']
n=list(new.items())
for s in ('sweep','results'):
    sub=[d for (k,w),d in n if k[0]==s]
    print(s,'statements',sum(1 for k in g if k[0]==s),'new',len(sub),'child',sum(d['child'] for d in sub),'credited',sum(d['credited'] for d in sub),
      'uniq ids',len({d['parent'] for d in sub}),'by tool',collections.Counter(d['tool'] for d in sub),'by src',collections.Counter(d['id'].split(':')[0] for d in sub))
print('childslots',childslots,slots,'kid-on-seen-parent',kidseen,'lost',lost,'stmts with a child',len(anykid))
json.dump([dict(d,set=k[0],sid=k[1],w=w) for (k,w),d in n],open('new.json','w'))
for r in R:
    if r['set']=='known':
        for m in ('off','on'):
            ids=[h['id'] for h in r[m]]
            for t in ('71a7a8fc23','bb22a2d193','d0ae4bd635'):
                p=[i+1 for i,x in enumerate(ids) if t in x]
                if p: print(r['sid'],m,t,p[:3],ids[p[0]-1])
            print(r['sid'],m,'n',len(ids))
