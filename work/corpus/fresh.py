"""Fresh Collatz search outside the citation graph: arXiv, Zenodo, HAL and an OpenAlex since-date pass.
Writes candidate nodes (snow.json node format, hop=4) to <out json>; skips anything already in papers.tsv / snow.json.
Every source is retried with backoff and reports a status line (ok / timeout / error, hits), so a silent failure cannot recur.
Usage: fresh.py <out.json> [--since YYYY-MM-DD] [--min-year Y] [--sources arxiv,zenodo,hal,openalex] [--state F] [--no-record] [--max-calls N]
--since defaults to the last fully-ok run date (state file, work/corpus/fresh_state.json) minus 3 days of overlap, else 14 days ago.
The state file keeps last_ok (only advanced when every source answered), per-source status, and added.tsv (first-seen dates for NEW.md).
Generic User-Agent only; the OpenAlex key (if configured) goes through oa.py's loader and is never printed. Stdlib only."""
import io
import pathlib
import sys,json,re,time,csv,os,argparse,datetime,urllib.request,urllib.parse,xml.etree.ElementTree as ET
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,HERE); sys.path.insert(0,os.getcwd())
UA='collatz-corpus-script/1.0'
RX=re.compile(r'collatz|3\s*[xn]\s*\+\s*1\b|3\s*[xn]\s*[±\\pm]+\s*1|syracuse (?:conjecture|problem|map|function|sequence|random)|hailstone|\bterras\b|wirsching|3x\s*\+\s*k|qx\s*\+\s*r|ulam problem|kakutani',re.I)
EXC=re.compile(r'wielandt|perron|nonlocal dispersal',re.I)
# strict second regex: chemistry formulae (Ruddlesden-Popper O_{3n+1}), eigenvalue work, the biologist Jana Collatz
CHEM=re.compile(r'O\s*_?\{?\s*3n\s*\+\s*1|ruddlesden|perovskite|oxide|dielectric|\bsrtio',re.I)
CORE=re.compile(r'collatz|syracuse|hailstone|3\s*[xn]\s*\+\s*1\s*(?:problem|conjecture|map|function)',re.I)
BADAUTH=re.compile(r'jana\s+collatz',re.I)
norm=lambda t:re.sub(r'[^a-z0-9]','',(t or '').lower())
def relevant(c):
    """Collatz-type term in the title, or at least twice in the abstract; then the strict exclusions."""
    t,a=c.get('title') or '',c.get('abstract') or ''
    if not (RX.search(t) or len(RX.findall(a))>=2): return False
    if EXC.search(t) or any(BADAUTH.search(x) for x in c.get('authors') or []): return False
    if CHEM.search(t+' '+a) and not CORE.search(t+' '+a): return False
    return True
def clean_ax(a): return re.sub(r'v\d+$','',(a or '').strip()).lower()
class Known:
    """ids already in the corpus: DOI / arXiv id / normalized title."""
    def __init__(s): s.doi=set(); s.ax=set(); s.t=set()
    def add(s,doi='',arxiv='',title=''):
        if doi: s.doi.add(doi.lower().replace('https://doi.org/',''))
        if arxiv: s.ax.add(clean_ax(arxiv))
        if title: s.t.add(norm(title)[:60])
    def has(s,c):
        d=(c.get('doi') or '').lower().replace('https://doi.org/','')
        return bool((c.get('arxiv') and clean_ax(c['arxiv']) in s.ax) or (d and d in s.doi) or (d.startswith('10.48550/arxiv.') and d[15:] in s.ax)
                    or norm(c.get('title'))[:60] in s.t)
def cit_title(cit): return (cit or '').split(') ',1)[-1].split('. ')[0]
def load_known(corpus=HERE,index=None):
    k=Known(); p=os.path.join(corpus,'papers.tsv')
    if os.path.exists(p):
        for r in csv.DictReader(open(p,encoding='utf-8'),delimiter='\t'):
            k.add(r.get('doi',''),r.get('arxiv',''),cit_title(r.get('citation','')))
    p=os.path.join(corpus,'snow.json')
    if os.path.exists(p):
        for w in json.load(open(p,encoding='utf-8')).get('nodes',{}).values(): k.add(w.get('doi') or '',w.get('arxiv') or '',w.get('title') or '')
    if index and os.path.exists(index):
        for l in open(index,encoding='utf-8'):
            r=json.loads(l); i=r.get('ids',{}); k.add(i.get('doi',''),i.get('arxiv',''),cit_title(r.get('citation','')))
    return k
# ---- state
def load_state(path):
    try: return json.load(open(path,encoding='utf-8'))
    except Exception: return {}
def default_since(state,today=None,margin=3,fallback=14):
    today=today or datetime.date.today()
    lo=state.get('last_ok')
    try: return (datetime.date.fromisoformat(lo)-datetime.timedelta(days=margin)).isoformat()
    except Exception: return (today-datetime.timedelta(days=fallback)).isoformat()
# ---- http with retry/backoff
class Budget:
    def __init__(s,n): s.left=n
BUD=Budget(10**9)
def get(u,tries=4,base=6,timeout=45,sleep=time.sleep,opener=urllib.request.urlopen):
    """-> (bytes, err). err is '' on success, else 'timeout' or 'error: ...' after exhausting retries."""
    err=''
    for i in range(tries):
        if BUD.left<=0: return b'','budget'
        BUD.left-=1
        try: return opener(urllib.request.Request(u,headers={'User-Agent':UA}),timeout=timeout).read(),''
        except Exception as e:
            s=str(e); err='timeout' if 'timed out' in s or 'timeout' in s.lower() else 'error: '+s[:80]
            print('  retry',i+1,'/',tries,u.split('?')[0][:60],err,file=sys.stderr)
            if i<tries-1: sleep(base*(i+1)*(3 if '429' in s else 1))
    return b'',err
class Src:
    def __init__(s,name): s.name=name; s.status='ok'; s.hits=0; s.calls=0; s.errs=[]
    def fail(s,err):
        if err and err!='budget': s.errs.append(err)
        if err=='budget': s.status='budget'
        elif s.status=='ok': s.status='timeout' if err=='timeout' else 'error'
    def line(s): return f"{s.name:8s} {s.status:8s} {s.hits} new hits in {s.calls} calls"+(f" ({s.errs[0]})" if s.errs else '')
def fetch(src,u,pace=0):
    src.calls+=1; x,err=get(u)
    if err: src.fail(err)
    if pace: time.sleep(pace)
    return x
class Collector:
    def __init__(s,known,miny,since): s.C={}; s.known=known; s.miny=miny; s.since=since
    def add(s,c,src):
        if (c.get('year') or 0)<s.miny or not relevant(c) or s.known.has(c): return
        k=c['arxiv'] and 'ax:'+clean_ax(c['arxiv']) or c['doi'] and 'doi:'+c['doi'].lower() or 'hal:'+c['hal']
        if k not in s.C: s.C[k]=c; src.hits+=1
        s.known.add(c.get('doi',''),c.get('arxiv',''),c.get('title',''))
def run_arxiv(col,src):
    NS={'a':'http://www.w3.org/2005/Atom'}; d0=col.since.replace('-','')
    for q in ['all:collatz','all:"3x+1"','abs:"3n+1" AND (cat:math.NT OR cat:math.DS OR cat:cs.LO)','all:syracuse AND (all:conjecture OR all:map)','all:hailstone AND all:sequence']:
        for st in range(0,300,100):
            x=fetch(src,'http://export.arxiv.org/api/query?'+urllib.parse.urlencode({'search_query':f'({q}) AND submittedDate:[{d0}0000 TO 209912312359]','start':st,'max_results':100,'sortBy':'submittedDate','sortOrder':'descending'}),3.5)
            if not x: break
            try: es=ET.fromstring(x).findall('a:entry',NS)
            except ET.ParseError: src.fail('error: bad xml'); break
            for e in es:
                col.add(dict(title=' '.join(e.find('a:title',NS).text.split()),year=int(e.find('a:published',NS).text[:4]),arxiv=re.sub(r'v\d+$','',e.find('a:id',NS).text.split('/abs/')[-1]),doi='',hal='',abstract=' '.join(e.find('a:summary',NS).text.split()),authors=[a.find('a:name',NS).text for a in e.findall('a:author',NS)],venue='arXiv',src='arxiv'),src)
            if len(es)<100: break
def run_zenodo(col,src):
    for q in ['collatz','"3x+1"','"3n+1"','syracuse conjecture','hailstone sequence']:
        for pg in range(1,40):
            x=fetch(src,'https://zenodo.org/api/records?'+urllib.parse.urlencode({'q':q,'size':25,'page':pg,'sort':'mostrecent'}),2)
            try: hs=json.loads(x)['hits']['hits']
            except Exception:
                if x: src.fail('error: bad json')
                break
            for h in hs:
                m=h['metadata']
                if m.get('resource_type',{}).get('type') in ('image','video'): continue
                dsc=re.sub(r'<[^>]+>',' ',m.get('description') or '')
                col.add(dict(title=m['title'],year=int(m['publication_date'][:4]),arxiv='',doi=h.get('doi',''),hal='',abstract=' '.join(dsc.split()),authors=[c['name'] for c in m.get('creators',[])],venue='Zenodo',src='zenodo'),src)
            if len(hs)<25 or hs[-1]['metadata']['publication_date']<col.since: break
def run_hal(col,src):
    for q in ['collatz','"3x+1"','syracuse conjecture']:
        for st in range(0,300,100):
            x=fetch(src,'https://api.archives-ouvertes.fr/search/?'+urllib.parse.urlencode({'q':q,'wt':'json','rows':100,'start':st,'fq':f'submittedDate_tdate:[{col.since}T00:00:00Z TO *]','fl':'title_s,producedDateY_i,doiId_s,arxivId_s,halId_s,abstract_s,authFullName_s,journalTitle_s'}),2)
            try: ds=json.loads(x)['response']['docs']
            except Exception:
                if x: src.fail('error: bad json')
                break
            for d in ds:
                col.add(dict(title=(d.get('title_s') or [''])[0],year=d.get('producedDateY_i'),arxiv=(d.get('arxivId_s') or ''),doi=(d.get('doiId_s') or ''),hal=d.get('halId_s',''),abstract=(d.get('abstract_s') or [''])[0],authors=d.get('authFullName_s',[]),venue=(d.get('journalTitle_s') or 'HAL'),src='hal'),src)
            if len(ds)<100: break
def run_openalex(col,src):
    import oa
    for term in ['collatz','"3x+1"','"3n+1"','syracuse','hailstone']:
        for pg in range(1,6):
            if BUD.left<=0: src.fail('budget'); return
            BUD.left-=1; src.calls+=1
            r=oa.works(f'title_and_abstract.search:{term},from_publication_date:{col.since}',per=100,page=pg)
            if 'error' in r: src.fail('timeout' if 'time' in r['error'].lower() else 'error: '+r['error'][:80]); break
            rs=r.get('results',[])
            for w in rs:
                s=oa.short(w)
                col.add(dict(title=s['title'] or '',year=s['year'],arxiv=s['arxiv'],doi=s['doi'],hal='',abstract=s['abstract'],authors=s['authors'],venue=s['venue'] or 'OpenAlex',src='openalex'),src)
            if len(rs)<100: break
RUNNERS={'arxiv':run_arxiv,'zenodo':run_zenodo,'hal':run_hal,'openalex':run_openalex}
def record_added(path,keys,today):
    """added.tsv: key<TAB>first-seen date (NEW.md groups by it); keys = doi / arXiv id / OpenAlex id."""
    have=set()
    if os.path.exists(path): have={l.split('\t')[0] for l in io.StringIO(pathlib.Path(path).read_text(encoding='utf-8')) if l.strip()}
    new=[k for k in keys if k not in have]
    if new:
        with open(path,'a',encoding='utf-8') as f:
            for k in new: f.write(f'{k}\t{today}\n')
    return len(new)
def main(argv=None):
    ap=argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('out'); ap.add_argument('--since'); ap.add_argument('--min-year',type=int,default=2025)
    ap.add_argument('--sources',default='arxiv,zenodo,hal,openalex'); ap.add_argument('--index',help='also dedupe against this INDEX.jsonl')
    ap.add_argument('--state',default=os.path.join(HERE,'fresh_state.json')); ap.add_argument('--no-record',action='store_true',help='do not write state / added.tsv')
    ap.add_argument('--max-calls',type=int,default=10**9)
    a=ap.parse_args(argv); BUD.left=a.max_calls
    state=load_state(a.state); since=a.since or default_since(state); today=datetime.date.today().isoformat()
    print('since',since,file=sys.stderr)
    col=Collector(load_known(HERE,a.index),a.min_year,since); srcs=[]
    for n in a.sources.split(','):
        s=Src(n); srcs.append(s)
        try: RUNNERS[n](col,s)
        except Exception as e: s.fail('error: '+str(e)[:80])
        print(s.line(),file=sys.stderr)
    json.dump(col.C,open(a.out,'w',encoding='utf-8'),ensure_ascii=False)
    ok=all(s.status=='ok' for s in srcs)
    print('\n'.join(s.line() for s in srcs)); print(len(col.C),'fresh candidates since',since,'(all sources ok)' if ok else '(INCOMPLETE: failed sources above; last_ok not advanced)')
    if not a.no_record:
        st=dict(state,last_run=today,sources={s.name:dict(status=s.status,hits=s.hits,calls=s.calls) for s in srcs})
        if ok: st['last_ok']=today
        json.dump(st,open(a.state,'w'),indent=1)
        record_added(os.path.join(os.path.dirname(a.state),'added.tsv'),[ (c['arxiv'] and clean_ax(c['arxiv'])) or c['doi'].lower() or c['hal'] for c in col.C.values()],today)
    return 0
if __name__=='__main__': sys.exit(main())
