import json,re,os,glob
SP='<scratch>/'
d=json.load(open(SP+'seedraw.json')); ids=json.load(open(SP+'ids.json'))
R=re.compile(r'collatz|3\s*x\s*\+\s*1|3\s*n\s*\+\s*1|syracuse|hailstone|terras|\b3x\b|wirsching|ulam',re.I)
MAN={'math/0601622','10.4064/aa-30-3-241-252','math/0512006'}
idx=open('work/library/INDEX.md').read()
rows=[l.split('|') for l in idx.splitlines() if l.startswith('| ') and not l.startswith('| key')]
libpdf={}
for k in os.listdir('work/library'):
    if os.path.exists(f'work/library/{k}/paper.pdf') or os.path.exists(f'work/library/{k}/text.txt'): libpdf[k]=True
def libkey(w):
    for r in rows:
        key=r[1].strip(); txt=r[5]+r[3]
        for i in (w['arxiv'],w['doi']):
            if i and i.lower() in '|'.join(r).lower(): return key
    return None
seed=[];matched=set()
for w in d.values():
    t=(w['title'] or '')+' '+w['abstract']
    if not (R.search(t) or w['arxiv'] in MAN or w['doi'] in MAN): continue
    # drop AI-gen flood? keep all
    keys=set()
    for kk,files in list(ids['ax'].items()):
        if kk==w['arxiv']: keys.update(files)
    for kk,files in ids['doi'].items():
        if kk.lower()==w['doi'].lower(): keys.update(files)
    lk=libkey(w)
    if lk: matched.add(lk)
    w['libkey']=lk or ''
    w['where']=sorted(keys)
    seed.append(w)
def cite(w): return f"{', '.join(w['authors'][:3])+(' et al.' if len(w['authors'])>3 else '')} ({w['year']}) {w['title']}"
with open('work/corpus/seed.tsv','w') as f:
    f.write('key\ttitle\tyear\tids\thave_pdf\twhere_cited\n')
    for w in sorted(seed,key=lambda w:(w['year'] or 0,w['title'])):
        idl=';'.join(x for x in [('arXiv:'+w['arxiv']) if w['arxiv'] else '',('DOI:'+w['doi']) if w['doi'] and 'arxiv' not in w['doi'].lower() else '','OA:'+w['oa']] if x)
        hp='y' if w['libkey'] and w['libkey'] in libpdf else 'n'
        wh=','.join(os.path.relpath(x) if x!='notes' else 'notes' for x in w['where'])
        wh=wh+(' [library:'+w['libkey']+']' if w['libkey'] else '')
        f.write(f"{w['oa']}\t{(w['title'] or '').replace(chr(9),' ')}\t{w['year']}\t{idl}\t{hp}\t{wh}\n")
    for r in rows:
        key=r[1].strip()
        if key in matched or 'internal' in '|'.join(r[4:5]) or not key or key.startswith('-'): continue
        yy=re.search(r'(?:19|20)\d\d','|'.join(r[2:4]));f.write(f"lib:{key}\t{r[2].strip()[:60]} {r[3].strip()[:100]}\t{yy.group(0) if yy else ''}\t{r[4].strip()[:60]}\t{'y' if key in libpdf else 'n'}\twork/library/INDEX.md\n")
json.dump([w for w in seed],open(SP+'seed.json','w'))
print(len(seed),len(matched))
