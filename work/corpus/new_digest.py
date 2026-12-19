"""Regenerate work/corpus/NEW.md: papers new to the corpus, one section per week (newest first). No LLM, no network.
Per paper: title, authors, year, link, one-line gist (first sentence of the abstract), evidence tier, and a marker if it cites or
is cited by a core (seed) paper in graph.tsv. Public line: titles, abstracts, links only (reads papers.tsv, index_public.jsonl, graph.tsv, added.tsv).
First-seen dates come from added.tsv (written by fresh.py; `--backfill-git` fills older rows from the git history of papers.tsv).
Usage: new_digest.py [--weeks N] [--out FILE] [--corpus DIR] [--today YYYY-MM-DD] [--backfill-git]"""
import io
import pathlib
import sys,os,re,csv,json,argparse,datetime,subprocess
HERE=os.path.dirname(os.path.abspath(__file__))
TIERS={'A':'refereed','B':'preprint + machine-checked artifacts','C':'preprint','D':'claims full proof/disproof'}
def gist(abstract,n=200):
    """first sentence of an abstract, trimmed to n chars; '' if there is none."""
    a=' '.join((abstract or '').split())
    a=re.sub(r'^(abstract|summary)[:.\s]+','',a,flags=re.I)
    m=re.match(r'(.+?[.!?])(?:\s+[A-Z(\\$]|$)',a)
    s=(m.group(1) if m else a)
    return s if len(s)<=n else s[:n-1].rsplit(' ',1)[0].rstrip(',;:')+'…'
def authors_of(citation,maxn=3):
    a=citation.split(' (',1)[0]
    parts=[x.strip() for x in re.split(r',| and ',a) if x.strip()]
    return ', '.join(parts[:maxn])+(' et al.' if len(parts)>maxn else '')
def link_of(r):
    if r.get('arxiv'): return 'https://arxiv.org/abs/'+r['arxiv']
    if r.get('doi'): return 'https://doi.org/'+r['doi']
    return r.get('url') or ''
def link_md(r):
    u=link_of(r)
    return f'[{u}]({u})' if u else ''
def week_start(d): return d-datetime.timedelta(days=d.weekday())
def load(corpus):
    P={r['key']:r for r in csv.DictReader(io.StringIO(pathlib.Path(os.path.join(corpus,'papers.tsv')).read_text(encoding='utf-8')),delimiter='\t')}
    ab={}; p=os.path.join(corpus,'index_public.jsonl')
    if os.path.exists(p):
        for l in io.StringIO(pathlib.Path(p).read_text(encoding='utf-8')): r=json.loads(l); ab[r['key']]=r.get('abstract','')
    seeds={k for k,r in P.items() if r['seed']=='True'}; core=set()
    for r in csv.DictReader(io.StringIO(pathlib.Path(os.path.join(corpus,'graph.tsv')).read_text(encoding='utf-8')),delimiter='\t'):
        if r['from'] in seeds: core.add(r['to'])
        if r['to'] in seeds: core.add(r['from'])
    A={}; p=os.path.join(corpus,'added.tsv')
    if os.path.exists(p):
        for l in io.StringIO(pathlib.Path(p).read_text(encoding='utf-8')):
            if '\t' in l: k,d=l.rstrip('\n').split('\t')[:2]; A.setdefault(k.lower(),d)
    return P,ab,core,A
def dated(P,A):
    """[(date, row)] for corpus papers whose key / DOI / arXiv id has a first-seen date."""
    out=[]
    for k,r in P.items():
        d=A.get(k.lower()) or (r['doi'] and A.get(r['doi'].lower())) or (r['arxiv'] and A.get(r['arxiv'].lower()))
        if d: out.append((datetime.date.fromisoformat(d),r))
    return out
sys.path.insert(0,os.path.join(HERE,'..','..'))
from principia.ontopic import on_topic_text  # shared with prior --sweep
def on_topic(r,ab,core):
    """listed in NEW.md: a Collatz-type term in the title or abstract, or a core link (citation-hop papers keep their place)."""
    if r['key'] in core: return True
    return on_topic_text(r['citation']+' '+ab.get(r['key'],''))
def render(P,ab,core,A,weeks=8,today=None,gh_lines=()):
    today=today or datetime.date.today(); ds=dated(P,A); L=['# New in the corpus, by week','',
      f'Generated {today} by `work/corpus/new_digest.py` ({len(P)} papers; no LLM). Dates are when we first saw the paper, not publication dates. '
      'Gist = first sentence of the paper\'s own abstract. Tier: refereed / preprint + machine-checked artifacts / preprint / claims full proof or disproof '
      '(a labelled claim, not a verdict). **core** = cites or is cited by a seed paper in graph.tsv. Most 2026 deposits are unrefereed.','']
    byw={}
    for d,r in ds: byw.setdefault(week_start(d),[]).append((d,r))
    ws=sorted(byw,reverse=True)[:weeks]
    if not ws: L.append('_Nothing recorded yet._')
    for w in ws:
        rows=sorted(byw[w],key=lambda x:(x[0],float(x[1]['pagerank'] or 0)),reverse=True)
        on=[x for x in rows if on_topic(x[1],ab,core)]; off=len(rows)-len(on)
        L+=[f'## Week of {w} ({len(on)} papers' + (f'; {off} more without a Collatz-type term in title or abstract not listed' if off else '') + ')','']
        for d,r in on:
            t=re.sub(r'\s+',' ',r['citation'].split(') ',1)[-1].split('. ')[0]).strip()
            g=gist(ab.get(r['key'],''))
            L.append(f"- **{t}** — {authors_of(r['citation'])} ({r['year']}), added {d}. {link_md(r)}  "
                     f"*{TIERS.get(r['tier'],r['tier'])}*{' · **core**' if r['key'] in core else ''}"+(f"\n  {g}" if g else ''))
        L.append('')
    L+=list(gh_lines)  # ghpoll section (#370): top new GitHub repos, metadata only
    return '\n'.join(L)
def backfill_git(corpus,A,bulk=300):
    """first-appearance date of each key in papers.tsv, from `git log` of that file (oldest commit first); adds only unseen keys. Commits adding more than `bulk` keys are rebuilds/imports, left undated."""
    rel=os.path.relpath(os.path.join(corpus,'papers.tsv'))
    revs=subprocess.run(['git','log','--reverse','--format=%H %cs','--',rel],capture_output=True,text=True).stdout.split('\n')
    seen=set(); new={}
    for l in filter(None,revs):
        h,d=l.split()
        txt=subprocess.run(['git','show',f'{h}:{rel}'],capture_output=True,text=True).stdout.split('\n')[1:]
        keys={x.split('\t')[1] for x in txt if x.count('\t')>2}
        if seen: 
            if len(keys-seen)<=bulk:
                for k in keys-seen: new[k]=d
        seen|=keys
    return new
def github_section():
    """Lines of the latest ghpoll run (principia/ghpoll.py); nothing when the module or the run is missing."""
    try:
        sys.path.insert(0,os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
        from principia import ghpoll
        return ghpoll.digest_section(ghpoll.latest())
    except Exception: return []
def main(argv=None):
    ap=argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--weeks',type=int,default=8); ap.add_argument('--corpus',default=HERE); ap.add_argument('--out'); ap.add_argument('--today')
    ap.add_argument('--backfill-git',action='store_true')
    a=ap.parse_args(argv)
    if a.backfill_git:
        P,ab,core,A=load(a.corpus); new=backfill_git(a.corpus,A)
        with open(os.path.join(a.corpus,'added.tsv'),'a',encoding='utf-8') as f:
            for k,d in new.items():
                if k.lower() not in A: f.write(f'{k}\t{d}\n')
        print('backfilled',len([k for k in new if k.lower() not in A]),'rows from git')
    P,ab,core,A=load(a.corpus)
    md=render(P,ab,core,A,a.weeks,datetime.date.fromisoformat(a.today) if a.today else None,github_section())
    out=a.out or os.path.join(a.corpus,'NEW.md'); pathlib.Path(out).write_text(md+'\n', encoding='utf-8')
    print(out,len(md.split('\n')),'lines')
if __name__=='__main__': main()
