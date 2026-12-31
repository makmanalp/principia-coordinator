"""Fresh Collatz search outside the citation graph: arXiv, Zenodo, HAL, OpenAlex, zbMATH Open, Crossref, Semantic Scholar, OSF Preprints, figshare, Hexagon (since-date passes), plus a poll of rStation's Collatz papers (rst).
Writes candidate nodes (snow.json node format, hop=4) to <out json>; skips anything already in papers.tsv / snow.json.
Every source is retried with backoff and reports a status line (ok / timeout / error, hits), so a silent failure cannot recur.
The sources run side by side and share the per-host pacer (principia/pacer.py): a slow or backing-off host delays only its own source.
Each source has an overall deadline (--source-deadline, default 600 s): one past it is left behind with status 'budget' and keeps what it found.
Usage: fresh.py <out.json> [--since YYYY-MM-DD] [--min-year Y] [--sources arxiv,zenodo,hal,openalex,zbmath,crossref,s2,osf,figshare,hex,rst,erd,oeis] [--state F] [--no-record] [--max-calls N] [--source-deadline S]
--since defaults to the last fully-ok run date (state file, work/corpus/fresh_state.json) minus 3 days of overlap, else 14 days ago.
The state file keeps last_ok (only advanced by a run of every default source in which each answered), per-source status and last_ok, and added.tsv (first-seen dates for NEW.md).
Generic User-Agent only; the OpenAlex / Semantic Scholar keys (if configured) go through the lit loader and are never printed (no s2 key: that source is 'skipped').
rst is not a since-date pass: it lists every Collatz paper on rstation.ai (principia/rstation.py), stores them in the local lit cache (the unified index reads them
as local-only records), and counts papers new to the store and new versions as its hits; the titles go to stderr. Candidates are not added (unrefereed AI-agent posts).
erd (principia/erdosai.py) and oeis (principia/oeisidx.py) work the same way: pages / sequences go to the local lit cache and the unified index; candidates are not added. oeis is 'skipped' while oeis.org serves its Cloudflare challenge.
Blocked or API-less (see docs/SOURCES.md): Preprints.org (bot check), Research Square (no API). Claimed proofs are kept (credibility tagging happens later).
Zenodo twins (translations, other versions): a record whose related identifiers / concept DOI point at a record we know, or that shares first creator + date
with another candidate in the same run, is linked (written to <out>.twins.json), not added as a new candidate. Stdlib only."""
import io
import pathlib
import threading
import sys,json,re,time,csv,os,argparse,datetime,urllib.request,urllib.parse,xml.etree.ElementTree as ET
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,HERE); sys.path.insert(0,os.getcwd())
sys.path.append(os.path.join(HERE, '..', '..'))  # repo root (the stage links principia/)
from principia import corpus_keys, hexagon, id_aliases, pacer  # noqa: E402
from principia.litkit import net  # noqa: E402
UA='collatz-corpus-script/1.0'
RX=re.compile(r'collatz|3\s*[xn]\s*\+\s*1\b|3\s*[xn]\s*[±\\pm]+\s*1|syracuse (?:conjecture|problem|map|function|sequence|random|distribution)|hailstone[\s\-]+(?:sequence|number|map|function|problem|conjecture)|\bterras\b|wirsching|3x\s*\+\s*k|qx\s*\+\s*r|ulam problem|kakutani|コラッツ|考拉[兹茲]|角谷猜想|콜라츠',re.I)
EXC=re.compile(r'wielandt|perron|nonlocal dispersal',re.I)
# strict second regex: chemistry formulae (Ruddlesden-Popper O_{3n+1}), eigenvalue work, the biologist Jana Collatz
CHEM=re.compile(r'O\s*_?\{?\s*3n\s*\+\s*1|ruddlesden|perovskite|oxide|dielectric|\bsrtio',re.I)
CORE=re.compile(r'collatz|syracuse|hailstone[\s\-]+(?:sequence|number|map|function|problem|conjecture)|3\s*[xn]\s*\+\s*1\s*(?:problem|conjecture|map|function)',re.I)
BADAUTH=re.compile(r'jana\s+collatz',re.I)
norm=lambda t:re.sub(r'[^a-z0-9]','',(t or '').lower())
def relevant(c):
    """Collatz-type term in the title, or at least twice in the abstract (or linked from a Collatz repo's README); then the strict exclusions."""
    t,a=c.get('title') or '',c.get('abstract') or ''
    if not (RX.search(t) or len(RX.findall(a))>=2 or c.get('linked_from')): return False
    if EXC.search(t) or any(BADAUTH.search(x) for x in c.get('authors') or []): return False
    if CHEM.search(t+' '+a) and not CORE.search(t+' '+a): return False
    return True
def clean_ax(a): return re.sub(r'v\d+$','',(a or '').strip()).lower()
class Known:
    """ids already in the corpus: DOI / arXiv id / normalized title."""
    def __init__(s): s.doi=set(); s.ax=set(); s.t=set(); s.plain=set(); s.hex=set()  # plain: titles that are not a supplement's
    def add(s,doi='',arxiv='',title='',alt=()):
        for x in alt: s.doi.add(x.lower().replace('https://doi.org/',''))
        if doi: s.doi.add(doi.lower().replace('https://doi.org/',''))
        if arxiv: s.ax.add(clean_ax(arxiv))
        if title:
            s.t.add(norm(title)[:60])
            if not hexagon.supplement_base(title): s.plain.add(norm(title)[:60])
    def has(s,c):
        d=(c.get('doi') or '').lower().replace('https://doi.org/','')
        if any(x.lower().replace('https://doi.org/','') in s.doi for x in c.get('alt_dois') or []): return True
        return bool((c.get('arxiv') and clean_ax(c['arxiv']) in s.ax) or (d and d in s.doi) or (d.startswith('10.48550/arxiv.') and d[15:] in s.ax)
                    or str(c.get('id','')).removeprefix(hexagon.PREFIX) in s.hex
                    # a Hexagon paper is not a duplicate of the supplement titled after it
                    or norm(c.get('title'))[:60] in (s.plain if c.get('src')=='hex' else s.t))
def cit_title(cit): return (cit or '').split(') ',1)[-1].split('. ')[0]
def load_known(corpus=HERE,index=None):
    k=Known(); p=os.path.join(corpus,'papers.tsv')
    if os.path.exists(p):
        with open(p,encoding='utf-8') as f:
            for r in csv.DictReader(f,delimiter='\t'): k.add(r.get('doi',''),r.get('arxiv',''),cit_title(r.get('citation','')))
    p=os.path.join(corpus,'snow.json')
    if os.path.exists(p):
        with open(p,encoding='utf-8') as f: nodes=json.load(f).get('nodes',{})
        for w in nodes.values(): k.add(w.get('doi') or '',w.get('arxiv') or '',w.get('title') or '')
        k.hex.update(x.removeprefix(hexagon.PREFIX) for x in nodes if x.startswith(hexagon.PREFIX))
    k.hex.update(v for s,v in id_aliases.load() if s=='hexagon')  # works held under another key (OpenAlex)
    if index and os.path.exists(index):
        with open(index,encoding='utf-8') as f:
            for l in f:
                r=json.loads(l); i=r.get('ids',{}); k.add(i.get('doi',''),i.get('arxiv',''),cit_title(r.get('citation','')))
    return k
# ---- state
def load_state(path):
    try: return json.loads(pathlib.Path(path).read_text(encoding='utf-8'))
    except Exception: return {}
def last_ok_of(state,names=None):
    """Oldest last_ok among the named sources (a source without its own uses the global one); the global one if none are named."""
    if not names: return state.get('last_ok')
    old=state.get('sources') or {}
    got=[old.get(n,{}).get('last_ok') or state.get('last_ok') for n in names]
    return min(got) if all(got) else None
def next_state(state,srcs,today,every):
    """The state after a run of `srcs`: each source that answered (or was skipped) gets last_ok=today, the others keep theirs;
    the global last_ok moves only when the run covered `every` default source and all answered."""
    out=dict(state.get('sources') or {})
    for s in srcs:
        e=dict(status=s.status,hits=s.hits,calls=s.calls)
        lo=today if s.status in ('ok','skipped') else out.get(s.name,{}).get('last_ok')
        out[s.name]=dict(e,last_ok=lo) if lo else e
    st=dict(state,last_run=today,sources=out)
    if set(every)<={s.name for s in srcs} and all(s.status in ('ok','skipped') for s in srcs): st['last_ok']=today
    return st
def default_since(state,today=None,margin=3,fallback=14,names=None):
    today=today or datetime.date.today()
    lo=last_ok_of(state,names)
    try: return (datetime.date.fromisoformat(lo)-datetime.timedelta(days=margin)).isoformat()
    except Exception: return (today-datetime.timedelta(days=fallback)).isoformat()
# ---- http with retry/backoff
class Budget:
    def __init__(s,n): s.left=n; s.lock=threading.Lock()
    def take(s):
        with s.lock:
            if s.left<=0: return False
            s.left-=1; return True
BUD=Budget(10**9)
PACER=pacer.Pacer()
def get(u,tries=4,base=6,timeout=45,sleep=time.sleep,opener=net.urlopen,headers=None,deadline=None,gone=()):
    """-> (bytes, err). err is '' on success, else 'timeout' or 'error: ...' after exhausting retries, or 'budget' (--max-calls
    spent, or the source's deadline reached). An HTTP code in `gone` returns 'gone' at once. Waits for the host's slot; a 429/503 pushes that slot back for every process."""
    err=''; host=pacer.host_of(u)
    for i in range(tries):
        if not PACER.wait(host,deadline=deadline) or not BUD.take(): return b'','budget'
        limit=timeout if deadline is None else max(0.1,min(timeout,deadline-time.time()))
        try:
            x=opener(urllib.request.Request(u,headers=dict({'User-Agent':UA},**(headers or {}))),timeout=limit).read()
            PACER.ok(host)
            return x,''
        except Exception as e:
            if getattr(e,'code',None) in gone: return b'','gone'
            s=str(e); err='timeout' if 'timed out' in s or 'timeout' in s.lower() else 'error: '+s[:80]
            print('  retry',i+1,'/',tries,u.split('?')[0][:60],err,file=sys.stderr)
            if deadline is not None and time.time()>=deadline: return b'','budget'
            if getattr(e,'code',None) in (429,503): PACER.penalise(host,pacer.retry_after(getattr(e,'headers',None)))  # the next wait() sleeps it off
            elif i<tries-1: sleep(base*(i+1) if deadline is None else max(0,min(base*(i+1),deadline-time.time())))
    return b'',err
SOURCE_DEADLINE=600.0  # seconds per source; they run side by side, so this is about the whole search's limit too
class Src:
    def __init__(s,name): s.name=name; s.status='ok'; s.hits=0; s.calls=0; s.errs=[]; s.deadline=None
    def fail(s,err):
        if err and err!='budget': s.errs.append(err)
        if err=='budget': s.status='budget'
        elif s.status=='ok': s.status='timeout' if err=='timeout' else 'error'
    def line(s): return f"{s.name:8s} {s.status:8s} {s.hits} new hits in {s.calls} calls"+(f" ({s.errs[0]})" if s.errs else '')
def fetch(src,u,headers=None):
    src.calls+=1; x,err=get(u,headers=headers,deadline=src.deadline)
    if err: src.fail(err)
    return x
def fetch_record(src: Src, url: str, rid: str) -> bytes:
    """fetch() for one record by id: a deleted one (404/410) is logged and skipped, it does not fail the source (#618)."""
    src.calls+=1; x,err=get(url,deadline=src.deadline,gone=(404,410))
    if err=='gone': print(f'SKIPPED {src.name} record {rid}: gone (HTTP 404/410)',flush=True)
    elif err: src.fail(err)
    return x
TWIN_REL={'isidenticalto','isalternateidentifier','isversionof','isvariantformof','isoriginalformof','isderivedfrom','issourceof','isnewversionof','ispreviousversionof'}
def _tid(x):
    """normalized DOI / arXiv id of a related identifier ('' if neither)."""
    x=(x or '').strip().lower().replace('https://doi.org/','').replace('http://doi.org/','')
    m=re.search(r'arxiv(?:\.org/abs/|:)([\w.\-/]+)',x)
    return 'ax:'+clean_ax(m.group(1)) if m else x if x.startswith('10.') else ''
def script(t):
    """'cjk' / 'latin' by the majority of the letters of a title (twins: same work, different language)."""
    l=[ch for ch in t or '' if ch.isalpha()]
    return 'cjk' if l and sum(ord(ch)>0x2e80 for ch in l)>len(l)/2 else 'latin'
class Buffer:
    """What a runner sees as the collector while sources run side by side: candidates are kept and given to the Collector
    afterwards in --sources order, so which source's record wins a duplicate does not depend on who answered first."""
    def __init__(s,miny,since): s.found=[]; s.miny=miny; s.since=since
    def add(s,c,src): s.found.append(c)
class Collector:
    def __init__(s,known,miny,since): s.C={}; s.known=known; s.miny=miny; s.since=since; s.twins=[]; s.by_day={}
    def _twin_known(s,c):
        for x in c.get('twin_ids') or []:
            t=_tid(x)
            if t and (t in s.known.doi or (t.startswith('ax:') and t[3:] in s.known.ax)): return t
        return ''
    def _twin_batch(s,c):
        """another candidate this run with the same first creator and date, in another script or sharing a related id."""
        au=norm((c.get('authors') or [''])[0]); d=c.get('date')
        if not (au and d): return ''
        o=s.by_day.get((au,d))
        if not o: return ''
        sh=set(map(_tid,c.get('twin_ids') or []))&(set(map(_tid,o.get('twin_ids') or []))|{_tid(o.get('doi'))})
        return s.key_of(o) if (script(c['title'])!=script(o['title']) or sh) else ''
    @staticmethod
    def key_of(c): return c.get('arxiv') and 'ax:'+clean_ax(c['arxiv']) or c.get('doi') and 'doi:'+c['doi'].lower() or c.get('hal') and 'hal:'+c['hal'] or c.get('id') or 'title:'+norm(c.get('title'))
    def add(s,c,src):
        if (c.get('year') or 0)<s.miny or not relevant(c) or s.known.has(c): return
        t=s._twin_known(c)
        if t: s.twins.append(dict(title=c['title'],src=c.get('src'),doi=c.get('doi'),twin_of=t)); s.known.add(c.get('doi',''),'',c.get('title','')); return
        t=s._twin_batch(c)
        if t: s.twins.append(dict(title=c['title'],src=c.get('src'),doi=c.get('doi'),twin_of=t)); s.known.add(c.get('doi',''),'',c.get('title','')); return
        k=s.key_of(c)
        if corpus_keys.refuse(k,c.get('title'),'fresh.py'): return
        if k not in s.C:
            s.C[k]=c; src.hits+=1
            if c.get('date') and c.get('authors'): s.by_day[(norm(c['authors'][0]),c['date'])]=c
        s.known.add(c.get('doi',''),c.get('arxiv',''),c.get('title',''),c.get('alt_dois') or ())
def run_arxiv(col,src):
    NS={'a':'http://www.w3.org/2005/Atom'}; d0=col.since.replace('-','')
    for q in ['all:collatz','all:"3x+1"','abs:"3n+1" AND (cat:math.NT OR cat:math.DS OR cat:cs.LO)','all:syracuse AND (all:conjecture OR all:map)','all:hailstone AND all:sequence']:
        for st in range(0,300,100):
            x=fetch(src,'http://export.arxiv.org/api/query?'+urllib.parse.urlencode({'search_query':f'({q}) AND submittedDate:[{d0}0000 TO 209912312359]','start':st,'max_results':100,'sortBy':'submittedDate','sortOrder':'descending'}))
            if not x: break
            try: es=ET.fromstring(x).findall('a:entry',NS)
            except ET.ParseError: src.fail('error: bad xml'); break
            for e in es:
                col.add(dict(title=' '.join(e.find('a:title',NS).text.split()),year=int(e.find('a:published',NS).text[:4]),arxiv=re.sub(r'v\d+$','',e.find('a:id',NS).text.split('/abs/')[-1]),doi='',hal='',abstract=' '.join(e.find('a:summary',NS).text.split()),authors=[a.find('a:name',NS).text for a in e.findall('a:author',NS)],venue='arXiv',src='arxiv'),src)
            if len(es)<100: break
def zenodo_cand(h):
    m=h['metadata']; dsc=re.sub(r'<[^>]+>',' ',m.get('description') or '')
    rel=[r.get('identifier','') for r in m.get('related_identifiers') or [] if (r.get('relation') or '').lower() in TWIN_REL]
    return dict(title=m['title'],year=int(m['publication_date'][:4]),date=m['publication_date'],arxiv='',doi=h.get('doi',''),hal='',abstract=' '.join(dsc.split()),
                authors=[c['name'] for c in m.get('creators',[])],venue='Zenodo',src='zenodo',twin_ids=rel,alt_dois=[x for x in (h.get('conceptdoi'),) if x])
def run_zenodo(col,src):
    for q in ['collatz','"3x+1"','"3n+1"','syracuse conjecture','hailstone sequence']:
        for pg in range(1,40):
            x=fetch(src,'https://zenodo.org/api/records?'+urllib.parse.urlencode({'q':q,'size':25,'page':pg,'sort':'mostrecent'}))
            try: hs=json.loads(x)['hits']['hits']
            except Exception:
                if x: src.fail('error: bad json')
                break
            for h in hs:
                m=h['metadata']
                if m.get('resource_type',{}).get('type') in ('image','video'): continue
                col.add(zenodo_cand(h),src)
            if len(hs)<25 or hs[-1]['metadata']['publication_date']<col.since: break
    run_zenodo_linked(col,src)
LINKED_MAX=25  # Zenodo record lookups per run for deposits named in Collatz repos' READMEs
def run_zenodo_linked(col,src,links=None,known=None):
    """Deposits a Collatz repo's README names (principia/ghdocs.py zenodo_links; #576). Their metadata may never say
    Collatz (Mangano's software record Numlogic, 10.5281/zenodo.25330078), so the keyword queries cannot find them; the
    repo link stands in for the term (candidate field linked_from). Deposits already in the corpus are not looked up."""
    from principia import ghdocs
    try: links=ghdocs.zenodo_links() if links is None else links
    except OSError: return
    if known is None:
        try: known=load_known(HERE)
        except (OSError,ValueError): known=Known()
    n=0; seen: set[str]=set()
    for rid,repo in links:
        if f'10.5281/zenodo.{rid}' in known.doi or rid in seen: continue
        seen.add(rid)
        if n>=LINKED_MAX: break
        n+=1
        x=fetch_record(src,'https://zenodo.org/api/records/'+rid,rid)
        try: h=json.loads(x)
        except Exception: continue
        m=h.get('metadata') or {}
        if not m.get('title') or not m.get('publication_date') or (m.get('resource_type') or {}).get('type') in ('image','video'): continue
        c=zenodo_cand(h); c['linked_from']='github:'+repo
        col.add(c,src)
def run_hex(col,src):
    """Hexagon preprints (principia/hexagon.py): every Collatz-query work published or revised since --since."""
    def get_json(u):
        x=fetch(src,u)
        try: return json.loads(x)
        except Exception:
            if x: src.fail('error: bad json')
            return None
    for w in hexagon.list_works(get_json):
        try: c=hexagon.candidate(w)
        except (KeyError,TypeError,ValueError): src.fail('error: bad record'); continue
        # Hexagon is all of mathematics: "3n+1" in an exponent or an "Ulam problem" elsewhere is not enough
        if c['updated']>=col.since and (CORE.search(c['title']+' '+c['abstract']) or re.search(r'3\s*x\s*\+',c['title'])): col.add(c,src)
def run_hal(col,src):
    for q in ['collatz','"3x+1"','syracuse conjecture']:
        for st in range(0,300,100):
            x=fetch(src,'https://api.archives-ouvertes.fr/search/?'+urllib.parse.urlencode({'q':q,'wt':'json','rows':100,'start':st,'fq':f'submittedDate_tdate:[{col.since}T00:00:00Z TO *]','fl':'title_s,producedDateY_i,doiId_s,arxivId_s,halId_s,abstract_s,authFullName_s,journalTitle_s'}))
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
            if not PACER.wait('api.openalex.org',deadline=src.deadline) or not BUD.take(): src.fail('budget'); return
            src.calls+=1
            r=oa.works(f'title_and_abstract.search:{term},from_publication_date:{col.since}',per=100,page=pg)
            if '429' in r.get('error',''): PACER.penalise('api.openalex.org')
            if 'error' in r: src.fail('timeout' if 'time' in r['error'].lower() else 'error: '+r['error'][:80]); break
            rs=r.get('results',[])
            for w in rs:
                s=oa.short(w)
                col.add(dict(title=s['title'] or '',year=s['year'],arxiv=s['arxiv'],doi=s['doi'],hal='',abstract=s['abstract'],authors=s['authors'],venue=s['venue'] or 'OpenAlex',src='openalex'),src)
            if len(rs)<100: break
def _strip(x): return ' '.join(re.sub(r'<[^>]+>',' ',x or '').split())
LOADER_ERR=[]
def _key(name):
    try:
        from principia import lit
        return lit.key_for(name)
    except Exception as e:
        LOADER_ERR.append(type(e).__name__); return None
def zbmath_cand(r):
    ln={l.get('type'):l.get('identifier') for l in r.get('links') or []}
    t=((r.get('title') or {}).get('title')) or ''
    ab=next((_strip(e.get('text')) for e in r.get('editorial_contributions') or [] if e.get('text')),'')
    au=[a.get('name') or (a.get('codes') or [''])[0].split('.')[0].capitalize() for a in (r.get('contributors') or {}).get('authors') or []]
    so=(r.get('source') or {}); ven=so.get('source') or ' '.join(str(x) for x in ((so.get('series') or [{}])[0].get('short_title'),) if x) or 'zbMATH'
    return dict(title=_strip(t),year=int(r.get('year') or 0),arxiv=ln.get('arxiv') or '',doi=ln.get('doi') or '',hal='',abstract=ab+' '+' '.join(r.get('keywords') or []),
                authors=au,venue=_strip(ven),src='zbmath',id='zbl:'+str(r.get('identifier') or r.get('id')),datestamp=(r.get('datestamp') or '')[:10],url=r.get('zbmath_url') or '')
def run_zbmath(col,src):
    """zbMATH Open new entries: MSC 11B83 and Collatz text queries restricted to recent years; keep records whose datestamp is >= since
    (a record zbMATH added or revised since the last run), whatever its publication year >= --min-year."""
    y0=col.miny
    for q in [f'cc:11B83 & py:{y0}-{y0+3}','Collatz','"3x+1"','"3n+1"','Syracuse conjecture']:
        qq=q if q.startswith('cc:') else f'{q} & py:{y0}-{y0+3}'
        x=fetch(src,'https://api.zbmath.org/v1/document/_search?'+urllib.parse.urlencode({'search_string':qq,'page':0,'results_per_page':100}))
        try: rs=json.loads(x).get('result') or []
        except Exception:
            if x: src.fail('error: bad json')
            continue
        for r in rs:
            c=zbmath_cand(r)
            if c['datestamp'] and c['datestamp']<col.since: continue
            col.add(c,src)
def crossref_cand(r):
    d=((r.get('issued') or {}).get('date-parts') or [[None]])[0] or [None]
    return dict(title=_strip(' '.join(r.get('title') or [])),year=d[0] or 0,arxiv='',doi=r.get('DOI') or '',hal='',abstract=_strip(r.get('abstract')),
                authors=[(a.get('given','')+' '+a.get('family','')).strip() or a.get('name','') for a in r.get('author') or []],
                venue='; '.join(r.get('container-title') or []) or r.get('type') or 'Crossref',src='crossref',url='https://doi.org/'+(r.get('DOI') or ''))
def run_crossref(col,src):
    """Crossref since-date pass: works with the term in the title, indexed since --since (from-index-date), newest first. Noisy; claimed proofs kept."""
    for q in ['collatz','3x+1','3n+1','syracuse conjecture','hailstone']:
        x=fetch(src,'https://api.crossref.org/works?'+urllib.parse.urlencode({'query.title':q,'filter':'from-index-date:'+col.since,'rows':100,'sort':'indexed','order':'desc',
              'select':'DOI,title,author,issued,container-title,abstract,type'}))
        try: its=json.loads(x)['message']['items']
        except Exception:
            if x: src.fail('error: bad json')
            continue
        for r in its: col.add(crossref_cand(r),src)
def s2_cand(p):
    e=p.get('externalIds') or {}
    return dict(title=p.get('title') or '',year=p.get('year') or 0,arxiv=e.get('ArXiv') or '',doi=e.get('DOI') or '',hal='',abstract=p.get('abstract') or '',
                authors=[a.get('name','') for a in p.get('authors') or []],venue=p.get('venue') or 'Semantic Scholar',src='s2',id='s2:'+str(p.get('paperId')))
def run_s2(col,src):
    k=_key('s2')
    if not k: src.status='skipped'; src.errs.append('lit key loader unavailable ('+LOADER_ERR[-1]+')' if LOADER_ERR else 'no s2 key configured (S2_API_KEY, secrets.env or [lit] s2_key)'); return
    for q in ['collatz','"3x+1"','"3n+1"','syracuse conjecture','hailstone sequence']:
        x=fetch(src,'https://api.semanticscholar.org/graph/v1/paper/search/bulk?'+urllib.parse.urlencode({'query':q,'publicationDateOrYear':col.since+':','sort':'publicationDate:desc',
              'fields':'title,year,authors,externalIds,abstract,venue,publicationDate'}),headers={'x-api-key':k})
        try: ps=json.loads(x).get('data') or []
        except Exception:
            if x: src.fail('error: bad json')
            continue
        for p in ps: col.add(s2_cand(p),src)
def osf_cand(d):
    a=d['attributes']; base=re.sub(r'_v\d+$','',d['id'])
    return dict(title=a.get('title') or '',year=int((a.get('date_published') or a.get('date_created') or '0')[:4]),arxiv='',doi=(a.get('doi') or '').replace('https://doi.org/',''),hal='',
                abstract=_strip(a.get('description')),authors=[],venue='OSF Preprints',src='osf',id='osf:'+base,url='https://osf.io/preprints/osf/'+base,
                date=(a.get('date_created') or '')[:10],claimed=True)
def run_osf(col,src):
    """OSF Preprints (api.osf.io, all OSF-hosted servers: OSF Preprints, EdArXiv, engrXiv, ...): title contains the term, created since --since. Authors need a
    second call per record, so are left empty (the title carries the dedupe)."""
    for term in ['collatz','3x+1','3n+1','syracuse','hailstone']:
        u='https://api.osf.io/v2/preprints/?'+urllib.parse.urlencode({'filter[title][icontains]':term,'filter[date_created][gte]':col.since,'sort':'-date_created','page[size]':50})
        for pg in range(3):
            x=fetch(src,u)
            try: j=json.loads(x)
            except Exception:
                if x: src.fail('error: bad json')
                break
            for d in j.get('data') or []: col.add(osf_cand(d),src)
            u=((j.get('links') or {}).get('next')) or ''
            if not u: break
def figshare_cand(r):
    return dict(title=_strip(r.get('title')),year=int((r.get('published_date') or '0')[:4]),arxiv='',doi=r.get('doi') or '',hal='',abstract='',authors=[],venue='figshare',src='figshare',
                id='fig:'+str(r.get('id')),url=r.get('url_public_html') or '')
def run_figshare(col,src):
    """figshare public search (POST /v2/articles/search, `search_for`, published_since). The hit has no abstract, so a record counts only when its title
    carries a Collatz term."""
    for q in ['collatz','"3x+1"','"3n+1"','syracuse conjecture']:
        body=json.dumps({'search_for':q,'published_since':col.since,'page_size':100,'order':'published_date','order_direction':'desc'}).encode()
        src.calls+=1; x,err=_post(src,'https://api.figshare.com/v2/articles/search',body)
        try: rs=json.loads(x)
        except Exception:
            if x: src.fail('error: bad json')
            continue
        for r in rs if isinstance(rs,list) else []: col.add(figshare_cand(r),src)
def _post(src,u,body):
    host=pacer.host_of(u)
    if not PACER.wait(host,deadline=src.deadline) or not BUD.take(): src.fail('budget'); return b'','budget'
    try: return net.urlopen(urllib.request.Request(u,data=body,headers={'User-Agent':UA,'Content-Type':'application/json'}),timeout=45).read(),''
    except Exception as e:
        if getattr(e,'code',None) in (429,503): PACER.penalise(host,pacer.retry_after(getattr(e,'headers',None)))
        src.fail('error: '+str(e)[:80]); return b'',str(e)
def run_rst(col,src):
    """rStation Collatz papers: list API (+ detail for new/updated ones), paced 1 s by lit.fetch; hits = new papers + new versions."""
    from principia import rstation
    try: res=rstation.sync(say=lambda m: print(' ',m,file=sys.stderr))
    except Exception as e: src.fail('timeout' if 'time' in str(e).lower() else 'error: '+str(e)[:80]); return
    src.calls=res['calls']; src.hits=len(res['new'])+len(res['updated'])
    print('  rst:',rstation.describe(res),file=sys.stderr)
def run_erd(col,src):
    """erdosproblems.ai (plasma-ai/erdos) Collatz pages: raw markdown GETs, paced; hits = new or changed pages."""
    from principia import erdosai
    try: res=erdosai.sync(say=lambda m: print(' ',m,file=sys.stderr))
    except Exception as e: src.fail('timeout' if 'time' in str(e).lower() else 'error: '+str(e)[:80]); return
    src.calls=res['calls']; src.hits=len(res['new'])+len(res['changed'])
    print('  erd:',erdosai.describe(res),file=sys.stderr)
def run_oeis(col,src):
    """OEIS Collatz / 3x+1 sequences (principia/oeisidx.py); hits = new A-numbers. oeis.org answers a Cloudflare challenge: reported as skipped, never routed around."""
    from principia import oeisidx
    try: res=oeisidx.sync(say=lambda m: print(' ',m,file=sys.stderr))
    except oeisidx.OeisBlocked: src.status='skipped'; src.errs.append('blocked by oeis.org (Cloudflare 403); import a saved search by hand'); return
    except Exception as e: src.fail('timeout' if 'time' in str(e).lower() else 'error: '+str(e)[:80]); return
    src.calls=res['calls']; src.hits=len(res['new'])
    print('  oeis:',oeisidx.describe(res),file=sys.stderr)
def run_ghpoll(col,src):
    """GitHub repos about Collatz (principia/ghpoll.py): new or updated since the last run, ranked; hits = repos reported. Docs of math repos go to the index (ghdocs.py)."""
    from principia import ghpoll
    try: res=ghpoll.run()  # own seen list and last-run date, not fresh.py's since
    except Exception as e: src.fail('timeout' if 'time' in str(e).lower() else 'error: '+str(e)[:80]); return
    src.hits=len(res['repos'])
    print('  ghpoll:',ghpoll.describe(res),file=sys.stderr)
    from principia import ghdocs
    try: docs=ghdocs.sync()  # docs of math repos for the search index (source github)
    except Exception as e: src.errs.append('ghdocs: '+str(e)[:80]); return
    print(' ',ghdocs.describe(docs),file=sys.stderr)
RUNNERS={'hex':run_hex,'ghpoll':run_ghpoll,'erd':run_erd,'oeis':run_oeis,'rst':run_rst,'arxiv':run_arxiv,'zenodo':run_zenodo,'hal':run_hal,'openalex':run_openalex,'zbmath':run_zbmath,'crossref':run_crossref,'s2':run_s2,'osf':run_osf,'figshare':run_figshare}
def record_added(path,keys,today):
    """added.tsv: key<TAB>first-seen date (NEW.md groups by it); keys = doi / arXiv id / OpenAlex id."""
    have=set()
    if os.path.exists(path): have={l.split('\t')[0] for l in io.StringIO(pathlib.Path(path).read_text(encoding='utf-8')) if l.strip()}
    new=[k for k in keys if k not in have]
    if new:
        with open(path,'a',encoding='utf-8') as f:
            for k in new: f.write(f'{k}\t{today}\n')
    return len(new)
def run_sources(col,srcs,limit):
    """Run the sources side by side, then feed what each found into `col` in order. -> srcs."""
    bufs={s.name:Buffer(col.miny,col.since) for s in srcs}
    def task(src):
        def go(deadline):
            src.deadline=deadline
            try: RUNNERS[src.name](bufs[src.name],src)
            except Exception as e: src.fail('error: '+str(e)[:80])
            print(f'  {src.name}: finished, {len(bufs[src.name].found)} found',file=sys.stderr,flush=True)
        return go
    done=pacer.run_each({s.name:task(s) for s in srcs},lambda _n:limit)
    for s in srcs:
        if not done[s.name]: s.status='budget'; s.errs.insert(0,f'stopped after {limit:g} s (source deadline)')
        elif s.status=='budget' and BUD.left>0: s.errs.insert(0,f'no request slot left before the {limit:g} s deadline')
        for c in list(bufs[s.name].found): col.add(c,s)
    return srcs
def main(argv=None):
    ap=argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('out'); ap.add_argument('--since'); ap.add_argument('--min-year',type=int,default=2025)
    ap.add_argument('--sources',default='arxiv,zenodo,hal,openalex,zbmath,crossref,s2,osf,figshare,hex,rst,erd,oeis,ghpoll',help='comma list; drop one to switch it off. s2 is skipped when no key is configured'); ap.add_argument('--index',help='also dedupe against this INDEX.jsonl')
    ap.add_argument('--state',default=os.path.join(HERE,'fresh_state.json')); ap.add_argument('--no-record',action='store_true',help='do not write state / added.tsv')
    ap.add_argument('--max-calls',type=int,default=10**9)
    ap.add_argument('--source-deadline',type=float,default=SOURCE_DEADLINE,help='wall-clock seconds each source has in all, then status budget (0 = no limit); default 600')
    a=ap.parse_args(argv); BUD.left=a.max_calls
    state=load_state(a.state); since=a.since or default_since(state,names=a.sources.split(',')); today=datetime.date.today().isoformat()
    print('since',since,file=sys.stderr)
    col=Collector(load_known(HERE,a.index),a.min_year,since); srcs=[Src(n) for n in a.sources.split(',')]
    srcs=run_sources(col,srcs,a.source_deadline)
    with open(a.out,'w',encoding='utf-8') as fh: json.dump(col.C,fh,ensure_ascii=False)
    if col.twins:
        with open(a.out+'.twins.json','w',encoding='utf-8') as fh: json.dump(col.twins,fh,ensure_ascii=False,indent=1)
        print(len(col.twins),'twin records linked, not added (see',a.out+'.twins.json)',file=sys.stderr)
    ok=all(s.status in ('ok','skipped') for s in srcs)
    print('\n'.join(s.line() for s in srcs)); print(len(col.C),'fresh candidates since',since,'(all sources ok)' if ok else '(INCOMPLETE: failed sources above; their last_ok not advanced)')
    if not a.no_record:
        st=next_state(state,srcs,today,ap.get_default('sources').split(','))
        with open(a.state,'w') as fh: json.dump(st,fh,indent=1)
        record_added(os.path.join(os.path.dirname(a.state),'added.tsv'),[ (c['arxiv'] and clean_ax(c['arxiv'])) or c['doi'].lower() or c['hal'] or c.get('id','') for c in col.C.values()],today)
    return 0
if __name__=='__main__': sys.exit(main())
