"""OpenAlex helpers (stdlib). Generic UA, polite pacing."""
import os,sys,urllib.request,urllib.parse,json,time,re
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))  # repo root (the stage links principia/)
from principia import pacer  # noqa: E402
from principia.litkit import net  # noqa: E402
UA='collatz-corpus-script/1.0'
def _key():
    # OpenAlex key via the principia tool's own loader (never printed); falls back to keyless
    try:
        import sys,os
        sys.path.insert(0,os.getcwd())
        from principia import lit
        return lit.key_for('openalex')
    except Exception: return None
KEY=_key()
def get(url,tries=4):
    for i in range(tries):
        host=pacer.take('oa')  # one shared table and backoff (principia/pacer.py, #556)
        try:
            r=urllib.request.Request(url,headers=dict({'User-Agent':UA},**({'Authorization':'Bearer '+KEY} if KEY else {})))
            out=json.load(net.urlopen(r,timeout=40))
            pacer.shared().ok(host)
            return out
        except Exception as e:
            # a 429/503 pushes the host's slot back for every process: the next take() sleeps it off
            busy=getattr(e,'code',None) in (429,503)
            if busy: pacer.shared().penalise(host,max(pacer.retry_after(getattr(e,'headers',None)) or 0,15*(i+1)))
            if i==tries-1: return {'error':str(e)}
            if not busy: time.sleep(5*(i+1))
def abstract(w):
    ii=w.get('abstract_inverted_index')
    if not ii: return ''
    pos=[]
    for k,v in ii.items():
        for p in v: pos.append((p,k))
    return ' '.join(k for p,k in sorted(pos))
SEL='id,doi,title,publication_year,type,ids,primary_location,best_oa_location,open_access,authorships,abstract_inverted_index,referenced_works,cited_by_count,biblio'
def works(filt,per=200,page=1,sel=SEL):
    u='https://api.openalex.org/works?'+urllib.parse.urlencode({'filter':filt,'per-page':per,'page':page,'select':sel})
    return get(u)
def short(w):
    loc=w.get('primary_location') or {}
    src=(loc.get('source') or {}).get('display_name') or ''
    au=[a['author']['display_name'] for a in w.get('authorships',[])]
    oa=w.get('best_oa_location') or {}
    doi=(w.get('doi') or '').replace('https://doi.org/','')
    ax=''
    m=re.search(r'arxiv\.(?:org/abs/|)(.+)',doi,re.I) if doi else None
    if m: ax=m.group(1)
    for l in [w.get('primary_location'),w.get('best_oa_location')]+(w.get('locations') or []):
        u=(l or {}).get('landing_page_url') or ''
        m=re.search(r'arxiv\.org/abs/([^\s?#]+)',u)
        if m: ax=m.group(1)
    return dict(oa=w['id'].split('/')[-1],title=w.get('title'),year=w.get('publication_year'),doi=doi,arxiv=ax,
      authors=au,venue=src,type=w.get('type'),cited=w.get('cited_by_count'),pdf=oa.get('pdf_url') or '',oa_url=oa.get('landing_page_url') or '',
      is_oa=(w.get('open_access') or {}).get('is_oa'),abstract=abstract(w),refs=[r.split('/')[-1] for r in w.get('referenced_works',[])])
