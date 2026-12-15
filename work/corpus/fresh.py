"""Fresh 2025-2026 Collatz search outside the citation graph: arXiv listing queries, Zenodo records, HAL.
Writes candidate nodes (snow.json node format, hop=4) to <out json>; skips anything already in the index.
Usage: fresh.py <INDEX.jsonl> <out.json> [min_year]"""
import sys,json,re,time,urllib.request,urllib.parse,xml.etree.ElementTree as ET
sys.path.insert(0,'work/corpus'); import oa
sys.path.insert(0,'.')
UA='collatz-corpus-script/1.0'
RX=re.compile(r'collatz|3\s*[xn]\s*\+\s*1\b|3\s*[xn]\s*[±\\pm]+\s*1|syracuse (?:conjecture|problem|map|function|sequence|random)|hailstone|\bterras\b|wirsching|3x\s*\+\s*k|qx\s*\+\s*r|ulam problem|kakutani',re.I)
EXC=re.compile(r'wielandt|perron|nonlocal dispersal',re.I)
idx,out,miny=sys.argv[1],sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else 2025
have_ax=set();have_doi=set();have_t=set()
norm=lambda t:re.sub(r'[^a-z0-9]','',(t or '').lower())
for l in open(idx):
    r=json.loads(l);i=r['ids']
    if i.get('arxiv'): have_ax.add(re.sub(r'v\d+$','',i['arxiv']).lower())
    if i.get('doi'): have_doi.add(i['doi'].lower())
    have_t.add(norm(r['citation'].split(') ',1)[-1].split('. ')[0])[:60])
def get(u,tries=3):
    for i in range(tries):
        try: return urllib.request.urlopen(urllib.request.Request(u,headers={'User-Agent':UA}),timeout=60).read()
        except Exception as e:
            print('ERR',u[:90],e,file=sys.stderr); time.sleep(8*(i+1))
    return b''
C={}
def add(c):
    if (c['year'] or 0)<miny or not RX.search(c['title']+' '+c['abstract']) or EXC.search(c['title']): return
    if (c['arxiv'] and c['arxiv'].lower() in have_ax) or (c['doi'] and c['doi'].lower() in have_doi) or norm(c['title'])[:60] in have_t: return
    k=c['arxiv'] and 'ax:'+c['arxiv'] or c['doi'] and 'doi:'+c['doi'].lower() or 'hal:'+c['hal']
    C.setdefault(k,c)
# arXiv
NS={'a':'http://www.w3.org/2005/Atom'}
for q in ['all:collatz','all:"3x+1"','abs:"3n+1" AND (cat:math.NT OR cat:math.DS OR cat:cs.LO)','all:syracuse AND (all:conjecture OR all:map)','all:hailstone AND all:sequence','ti:collatz','abs:collatz AND cat:cs.LO','abs:collatz AND cat:math.NT','abs:collatz AND cat:math.DS','abs:"3x+1" AND cat:math.DS','abs:"3x+1" AND cat:math.NT','abs:collatz AND cat:cs.CC','abs:collatz AND cat:math.CO','abs:collatz AND cat:math.PR','abs:collatz AND cat:cs.DM','all:collatz AND cat:math.GM','all:"3x+1" AND cat:math.GM']:
    for st in range(0,400,100):
        x=get('http://export.arxiv.org/api/query?'+urllib.parse.urlencode({'search_query':q,'start':st,'max_results':100,'sortBy':'submittedDate','sortOrder':'descending'})); time.sleep(3.5)
        if not x: break
        es=ET.fromstring(x).findall('a:entry',NS)
        for e in es:
            ai=re.sub(r'v\d+$','',e.find('a:id',NS).text.split('/abs/')[-1])
            y=int(e.find('a:published',NS).text[:4])
            add(dict(title=' '.join(e.find('a:title',NS).text.split()),year=y,arxiv=ai,doi='',hal='',abstract=' '.join(e.find('a:summary',NS).text.split()),authors=[a.find('a:name',NS).text for a in e.findall('a:author',NS)],venue='arXiv',src='arxiv'))
        if len(es)<100 or y<miny: break
    print('arxiv',q,len(C),file=sys.stderr)
# Zenodo
for q in ['collatz','"3x+1"','"3n+1"','syracuse conjecture','hailstone sequence']:
    for pg in range(1,120):
        x=get('https://zenodo.org/api/records?'+urllib.parse.urlencode({'q':q,'size':25,'page':pg,'sort':'mostrecent'})); time.sleep(2)
        try: hs=json.loads(x)['hits']['hits']
        except Exception: break
        for h in hs:
            m=h['metadata']
            if m.get('resource_type',{}).get('type') in ('image','video'): continue
            y=int(m['publication_date'][:4]); d=re.sub(r'<[^>]+>',' ',m.get('description') or '')
            add(dict(title=m['title'],year=y,arxiv='',doi=h.get('doi',''),hal='',abstract=' '.join(d.split()),authors=[c['name'] for c in m.get('creators',[])],venue='Zenodo',src='zenodo'))
        if len(hs)<25 or int(hs[-1]['metadata']['publication_date'][:4])<miny: break
    print('zenodo',q,len(C),file=sys.stderr)
# HAL
for q in ['collatz','"3x+1"','syracuse conjecture']:
    for st in range(0,600,100):
        x=get('https://api.archives-ouvertes.fr/search/?'+urllib.parse.urlencode({'q':q,'wt':'json','rows':100,'start':st,'fl':'title_s,producedDateY_i,doiId_s,arxivId_s,halId_s,abstract_s,authFullName_s,journalTitle_s'})); time.sleep(2)
        try: ds=json.loads(x)['response']['docs']
        except Exception: break
        for d in ds:
            add(dict(title=(d.get('title_s') or [''])[0],year=d.get('producedDateY_i'),arxiv=(d.get('arxivId_s') or ''),doi=(d.get('doiId_s') or ''),hal=d.get('halId_s',''),abstract=(d.get('abstract_s') or [''])[0],authors=d.get('authFullName_s',[]),venue=(d.get('journalTitle_s') or 'HAL'),src='hal'))
        if len(ds)<100: break
    print('hal',q,len(C),file=sys.stderr)
json.dump(C,open(out,'w'),ensure_ascii=False)
print(len(C),'fresh candidates')
