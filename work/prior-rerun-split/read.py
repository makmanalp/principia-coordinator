import json,sqlite3,sys
sys.path.insert(0,'.')
from principia import unified,lit
db=sqlite3.connect(f'file:{unified.db_path()}?mode=ro',uri=True)
N=json.load(open('work/prior-rerun-split/new.json'))
done=set()
for d in N:
    if d['id'] in done: continue
    done.add(d['id'])
    r=db.execute('select title,text,parent,date from records where id=?',(d['id'],)).fetchone()
    p=db.execute('select title from records where id=?',(d['parent'],)).fetchone()
    print('##',d['id'],d['set'],d['sid'],d['rank'],'| parent:',(p or [''])[0][:130],'|',r and r[3])
    print('Q:',d['q'][:200])
    print('T:',' '.join((r[1] or '').split())[:450] if r else None)
REAL=unified.Index.tables
# known case, unfiltered
for i,line in enumerate(open('tests/eval/lit_queries.jsonl').read().splitlines()):
    if i+1 in (231,232):
        q=json.loads(line)['query']
        for on in (False,True):
            unified.Index.tables=REAL if on else (lambda self:('fts',))
            ids=[h['id'] for h in unified.local_search(q,100)[0]]
            print(i+1,on,[(k+1,x) for k,x in enumerate(ids) if any(t in x for t in ('71a7a8fc23','bb22a2d193','d0ae4bd635','collatz-effort'))][:5])
