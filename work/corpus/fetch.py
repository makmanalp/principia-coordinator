"""Download open-access full text only. Never bypasses 403/paywalls: those are logged abstract-only.
Each PDF goes in its own fresh dir under scratch/<key>/ ; bytes must start with %PDF.
Usage: fetch.py <graph nodes json> <scratch dir> <status tsv>"""
import sys,json,os,re,urllib.request,urllib.error,time,threading
from concurrent.futures import ThreadPoolExecutor
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))  # repo root (the stage links principia/)
from principia.litkit import net  # noqa: E402
LOCKS={}
HL=threading.Lock()
def pace(u):
    h=re.sub(r'^https?://([^/]+).*',r'\1',u)
    with HL: l=LOCKS.setdefault(h,threading.Lock())
    return l
UA='collatz-corpus-script/1.0'
def http(url,tries=2,binary=False):
    for i in range(tries):
        try:
            r=urllib.request.Request(url,headers={'User-Agent':UA})
            x=net.urlopen(r,timeout=60); b=x.read(40_000_000)
            return 200,b
        except urllib.error.HTTPError as e:
            if e.code in (403,401,404,410): return e.code,b''
            time.sleep(8*(i+1))
        except Exception:
            time.sleep(4)
    return 0,b''
def candidates(w):
    c=[]
    if w['arxiv']:
        a=re.sub(r'v\d+$','',w['arxiv']); c.append(('arxiv','https://arxiv.org/pdf/'+a))
    m=re.match(r'10\.5281/zenodo\.(\d+)',w['doi'] or '')
    if w.get('pdf') and w.get('is_oa') and m and 'zenodo.org' in w['pdf']: c.append(('zenodo',w['pdf']))  # direct OA file link: skip the API call
    elif m: c.append(('zenodo','ZEN:'+m.group(1)))
    if w.get('pdf') and w.get('is_oa') and not (m and 'zenodo.org' in w['pdf']): c.append(('oa',w['pdf']))
    return c
def main(nodes,scratch,status):
    ws=json.load(open(nodes)); os.makedirs(scratch,exist_ok=True)
    done={l.split('\t')[0] for l in open(status)} if os.path.exists(status) else set()
    out=open(status,'a')
    def one(kw):
        k,w=kw
        res='abstract-only:no-oa-link'; path=''
        for src,u in candidates(w):
            if u.startswith('ZEN:'):
                with pace('https://zenodo.org/'):
                    code,b=http('https://zenodo.org/api/records/'+u[4:]); time.sleep(3)
                if code!=200: res=f'abstract-only:zenodo-{code}'; continue
                try:
                    files=json.loads(b).get('files',[]); pdfs=[f for f in files if f['key'].lower().endswith('.pdf')]
                    if not pdfs: res='abstract-only:zenodo-no-pdf'; continue
                    u=pdfs[0]['links']['self']
                except Exception: res='abstract-only:zenodo-parse'; continue
            with pace(u):
                code,b=http(u); time.sleep(3 if 'arxiv' in u or 'zenodo' in u else 1)
            if code==200 and b[:5]==b'%PDF-':
                d=os.path.join(scratch,k); os.makedirs(d,exist_ok=True)
                path=os.path.join(d,'paper.pdf'); open(path,'wb').write(b); res=f'pdf:{src}'; break
            res=f'abstract-only:{src}-{code if code!=200 else "not-pdf"}'
        with HL: out.write(f'{k}\t{res}\t{path}\n'); out.flush()
    todo=[(k,w) for k,w in ws.items() if k not in done]
    with ThreadPoolExecutor(6) as ex: list(ex.map(one,todo))
if __name__=='__main__': main(*sys.argv[1:4])
