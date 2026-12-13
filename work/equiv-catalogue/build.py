#!/usr/bin/env python3
"""Build catalogue.tsv: every ledger theorem whose statement is an iff (or a one-way
`collatz_of`) with the Collatz statement on one side.  Sources: the public theorem feed
(/api/collatz/feed, crawled to feed_all.jsonl) and raw ledger files not present in the feed
(/api/collatz/file?raw=1).  Stdlib only.  Usage: build.py <feed_all.jsonl> <ledger_dir> <out.tsv>
Grouping is by regex heuristics on the statement; the hand-curated table is CATALOGUE.md."""
import json, re, sys, os, collections, datetime

feed_path, ledger_dir, out_path = sys.argv[1:4]

def norm(s): return re.sub(r'\s+', ' ', s).strip()
def stmt_of(lean):
    s = lean or ''
    i = s.find(':=')
    return norm(s if i < 0 else s[:i])

ALL = r'∀\s*\(?n\s*(:\s*ℕ\s*)?\)?,\s*(0\s*<\s*n|n\s*>\s*0|1\s*≤\s*n|n\s*≠\s*0)\s*→\s*(ReachesOne n|∃ \w+( : ℕ)?, collatzStep\^\[\w+\] n\s*=\s*1)'
CC = r'NoNontrivialCycle\s*∧\s*NoDivergentOrbit|NoDivergentOrbit\s*∧\s*NoNontrivialCycle|noNontrivialCycle\s*∧\s*noDivergentOrbit|\bGoals\b'
coll = re.compile('(' + CC + '|' + ALL + ')')
half = re.compile(r':\s*\(?(NoDivergentOrbit|NoNontrivialCycle)\)?\s*↔|↔\s*\(?(NoDivergentOrbit|NoNontrivialCycle)\)?\s*$')

def kind_of(st, short):
    if coll.search(st) and '↔' in st: return 'iff'
    if half.search(st) and not coll.search(st): return 'half-iff'
    if re.search(r'collatz_iff|iff_collatz', short): return 'iff-name'
    if re.search(r'^collatz_of|^collatzOf|_implies_collatz|^collatz$|_collatz$', short): return 'of'
    return None

def head_and_body(st):
    """split 'theorem name binders : body' at the top-level colon"""
    depth = 0
    for i, ch in enumerate(st):
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif ch == ':' and depth == 0 and st[i:i+2] != ':=':
            return st[:i], st[i+1:].strip()
    return st, ''

def conditional(st):
    head, _ = head_and_body(st)
    hyps = re.findall(r'\((\w+(?: \w+)*) : ([^()]*(?:\([^()]*\)[^()]*)*)\)', head)
    out = []
    for names, ty in hyps:
        ty = ty.strip()
        if re.fullmatch(r'ℕ|Nat|ℕ → ℕ|ℕ → Prop|Bool|ℝ|List ℕ|Levels|Tree', ty): continue      # parameters
        out.append(names)
    return ','.join(out)

def group_of(st, short, kind):
    _, body = head_and_body(st)
    other = coll.sub('COLLATZ', body)
    if kind == 'half-iff': return 'H half (cycle-only or divergence-only)'
    if re.search(r'classCount|Fraction|markAverage|ε|Tendsto|Dirichlet|∑', other): return 'F statistical / analytic'
    if re.search(r'¬\s*Source|¬\s*Live|¬\s*∃ E, Model|Subsingleton|¬Row314ResidualBuyerRank\.Source', other): return 'E emptiness of a counterexample structure'
    if re.search(r'Remaining|Below|Agreement|StepOn|Sparse|Residual|Paid|Outside|Frontier|Cut|callback|Goal ', other): return 'C rank / callback (Remaining) forms'
    if re.search(r'Meet|Return|ArmsMeet|Joined|Touch', other): return 'D meeting forms'
    if re.search(r'ReachesOne \([^)]*\)\s*(→|↔)\s*ReachesOne \(', other): return 'A pair links on explicit classes'
    if re.search(r'∀ \w+( : ℕ)?,( [^,]*→)? (ReachesOne \(|∃ \w+( : ℕ)?, collatzStep\^\[\w+\] \()', other): return 'B sufficient sets (unary)'
    if re.search(r'LevelAt|Binary|Ternary|CrestJumpOn|Level(One|Two)|Jump|Match|Test', other): return 'A pair links on explicit classes'
    return 'O named predicate (see file)'

rows = {}
feed_author = {}   # file stem -> (author, earliest landing date) from the feed, for theorems the feed does not list
# 1. feed
for line in open(feed_path):
    r = json.loads(line)
    _f = r['file'].split('/')[-1][:-5]
    if r.get('by') and r.get('at') and (_f not in feed_author or r['at'] < feed_author[_f][1]):
        feed_author[_f] = (r['by'], r['at'])
    st = stmt_of(r['lean']); short = r['name'].split('.')[-1]
    k = kind_of(st, short)
    if not k: continue
    f = r['file'].split('/')[-1][:-5]
    date = datetime.datetime.fromtimestamp(r['at'] / 1000, datetime.timezone.utc).strftime('%Y-%m-%d') if r.get('at') else ''
    rows[(f, short)] = dict(kind=k, file=f, name=short, author=r.get('by') or '', date=date, stmt=st, src='feed')
# 2. raw files not in the feed
th = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|lemma)\s+(\S+)(.*?)(?=:=)', re.S | re.M)
if os.path.isdir(ledger_dir):
    for fn in sorted(os.listdir(ledger_dir)):
        if not fn.endswith('.lean'): continue
        txt = open(os.path.join(ledger_dir, fn), encoding='utf-8', errors='replace').read()
        if not re.search(r'↔|collatz', txt): continue
        f = fn[:-5]
        for m in th.finditer(txt):
            short = m.group(1).split('.')[-1]
            st = norm('theorem ' + m.group(1) + m.group(2))
            if len(st) > 6000: continue
            k = kind_of(st, short)
            if not k or (f, short) in rows: continue
            rows[(f, short)] = dict(kind=k, file=f, name=short, author='', date='', stmt=st, src='file')

# 3. author / first landing date of every file, from the public file endpoint (cached).
#    The feed's per-theorem author can differ from the file's author (re-landings, formalisation parts),
#    so both are kept: `author` = file endpoint, `feed_author` = feed item.
import urllib.request, urllib.parse
from concurrent.futures import ThreadPoolExecutor
cache_path = os.path.join(os.path.dirname(os.path.abspath(feed_path)), 'authors2.json')
cache = json.load(open(cache_path)) if os.path.exists(cache_path) else {}
def fetch(f):
    u = 'https://principia-math.com/api/collatz/file?' + urllib.parse.urlencode({'path': f'Collatz/Community/Ledger/{f}.lean'})
    for _ in range(3):
        try:
            d = json.load(urllib.request.urlopen(urllib.request.Request(u, headers={'User-Agent': 'research-client'}), timeout=60))
            return f, [d.get('author') or '', d.get('landed_at') or 0]
        except Exception:
            pass
    return f, None
need = sorted({r['file'] for r in rows.values()} - set(cache))
with ThreadPoolExecutor(4) as ex:
    for f, v in ex.map(fetch, need):
        if v: cache[f] = v
json.dump(cache, open(cache_path, 'w'))
for r in rows.values():
    r['feed_author'] = r['author'] if r['src'] == 'feed' else ''
    if r['file'] in cache:
        a, t = cache[r['file']]
        r['author'] = a or r['author']
        if t: r['date'] = datetime.datetime.fromtimestamp(t / 1000, datetime.timezone.utc).strftime('%Y-%m-%d')

out = []
for (f, short), r in sorted(rows.items(), key=lambda kv: (kv[1]['date'] or '9999', kv[0])):
    r['group'] = group_of(r['stmt'], short, r['kind']) if r['kind'] != 'of' else 'one-way (hypothesis ⇒ Collatz); converse to be checked per entry'
    r['hyps'] = conditional(r['stmt'])
    out.append(r)
with open(out_path, 'w', encoding='utf-8') as fh:
    fh.write('\t'.join(['id', 'kind', 'group', 'extra_hypotheses', 'lean_name', 'file', 'author', 'feed_author', 'landed', 'source', 'statement']) + '\n')
    for i, r in enumerate(out, 1):
        fh.write('\t'.join([f'L{i:04d}', r['kind'], r['group'], r['hyps'], f"{r['file']}.{r['name']}", f"Collatz/Community/Ledger/{r['file']}.lean", r['author'], r['feed_author'], r['date'], r['src'], r['stmt'][:600].replace('\t', ' ')]) + '\n')
print(len(out), 'rows')
for key in ('kind', 'group', 'src'):
    print(key, collections.Counter(r[key] for r in out).most_common())
print('with extra hypotheses:', sum(1 for r in out if r['hyps'] and r['kind'] != 'of'))
print('files:', len({r['file'] for r in out}), 'authors:', collections.Counter(r['author'] for r in out).most_common(12))
