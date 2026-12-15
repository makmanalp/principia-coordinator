#!/usr/bin/env python3
"""Second contacts list ranker (stdlib). Usage: python3 -I rank.py > ranked.tsv
score = pen*(2.5*log1p(use) + 1.5*pagerank_norm*sqrt(10) + recent + close/2). See LIST.md 'how ranked'."""
import json, csv, re, math, subprocess, collections
R = '<repo>/'
rs = [json.loads(l) for l in open(R+'work/corpus/INDEX.jsonl')]
by = {r['key']: r for r in rs}
seed = {r['key']: r for r in csv.DictReader(open(R+'work/corpus/seed.tsv'), delimiter='\t')}
edges = [l.split('\t')[:2] for l in open(R+'work/corpus/graph.tsv').read().splitlines()[1:]]
nodes = set(by) | {x for e in edges for x in e}
out = collections.defaultdict(list)
for a, b in edges: out[a].append(b)
pr = {n: 1/len(nodes) for n in nodes}
for _ in range(40):
    new = {n: 0.15/len(nodes) for n in nodes}
    dang = sum(pr[n] for n in nodes if not out[n])
    for n in nodes:
        for m in out[n]: new[m] += 0.85*pr[n]/len(out[n])
        new[n] += 0.85*dang/len(nodes)
    pr = new
prmax = max(pr[k] for k in by)
def authors(c):
    m = re.match(r'(.*?) \((\d{4})\)', c)
    return [a.strip() for a in m.group(1).split(',') if a.strip()] if m else []
def norm(a): return re.sub(r'\s+', ' ', a).strip()
LIST1 = ['lagarias','applegate','yolcu','heule','aaronson','zantema','endrullis','barina','bařina','hercher','krasikov','monks','andaloro','tao','kontorovich','wirsching','sultanow','petojević','petojevic','tamura','konieczny']
FAMOUS = {'conway':0.2,'erdős':0.2,'terras':0.5,'garner':0.3,'everett':0.3,'crandall':0.3,'sloane':0.3,'bernstein':0.4,'böhm':0.2,'sontacchi':0.2,'kurtz':0.5,'simon':0.5,'oliveira e silva':0.6,'eliahou':0.6,'matthews':0.6,'belaga':0.4,'cohen':0.3,'green':0.3,'sanders':0.3}
CLOSE = {'coalesc':3,'merge':2,'synchroni':3,'pair':1,'consecutive':2,'stopping time':2,'2-adic':2,'residue class':2,'cylinder':1,'density':1,'almost all':2,'almost bounded':2,'lean':3,'formali':3,'certificate':2,'rewriting':1,'theta':1,'e8':2,'modular form':1,'absorption':3,'conjugacy':2,'predecessor':1,'-adic':1,'3x-1':1,'3x+d':1}
AI = re.compile(r'\b(AI|LLM|Claude|GPT|Gemini|language model|human-LLM)\b')
def count_files(pat):
    p = subprocess.run(['rg','-l','-i','-w',pat,R+'log/notes_cache'],capture_output=True,text=True)
    return len([x for x in p.stdout.splitlines() if x])
rosetta = open(R+'docs/ROSETTA.md').read().lower()
cites = ''
for f in ['work/lit-nullset/LIT.md','work/lit-nullset/DEEP-RESEARCH.md','work/lit-frontier.md','work/lit-followup/MEMO.md','work/lit-price-margin/MEMO.md','work/lit-sieve/MEMO.md','work/lit-rag-3.md']:
    try: cites += open(R+f).read().lower()
    except: pass
A = collections.defaultdict(lambda: dict(papers=[],pr=0,use=0,close=0,recent=0,ai=0,unref=0))
for r in rs:
    yr = int(r['year'] or 0); au = [norm(a) for a in authors(r['citation'])]
    txt = (r['citation']+' '+r['abstract']).lower()
    cl = min(8, sum(w for k, w in CLOSE.items() if k in txt))
    wc = len(seed[r['key']]['where_cited'].split(',')) if r['key'] in seed and seed[r['key']]['where_cited'] else 0
    ai = 1 if (AI.search(r['abstract']) and yr >= 2025) else 0
    for a in au:
        d = A[a]; d['papers'].append((yr, r['citation'][:100], r['refereed']))
        d['pr'] = max(d['pr'], pr[r['key']]/prmax)
        d['use'] += wc + (2 if r['key'] in seed else 0)
        d['close'] = max(d['close'], cl)
        if yr >= 2023: d['recent'] += 1 + (yr-2023)*0.3
        d['ai'] += ai; d['unref'] += 1 if r['refereed'] != 'y' else 0
rows = []
for a, d in A.items():
    low = a.lower().replace(' et al.',''); sur = low.split()[-1]
    if len(sur) < 4: continue
    if any(s in low for s in LIST1): continue
    n_notes = count_files(sur) if len(sur) > 3 else 0
    use = d['use'] + 1.5*math.log1p(n_notes) + min(len(re.findall(r'\b'+re.escape(sur)+r'\b', rosetta)), 8) + 0.7*min(len(re.findall(r'\b'+re.escape(sur)+r'\b', cites)), 8)
    npap = len(d['papers']); pen = 1.0
    for k, v in FAMOUS.items():
        if k in low: pen = min(pen, v)
    if d['unref'] == npap and d['ai'] >= 1: pen *= 0.8
    score = pen*(2.5*math.log1p(use) + 1.5*d['pr']*3.16 + min(d['recent'],4) + d['close']/2)
    rows.append((score, a, npap, use, n_notes, len(re.findall(r'\b'+re.escape(sur)+r'\b', rosetta)), d['pr'], d['recent'], d['close'], d['ai'], d['unref'], pen))
rows.sort(reverse=True)
print('score\tauthor\tnpapers\tuse\tnotes\trosetta\tpr\trecent\tclose\tai\tunref\tpen')
for r in rows[:400]: print('\t'.join(f'{x:.2f}' if isinstance(x, float) else str(x) for x in r))
