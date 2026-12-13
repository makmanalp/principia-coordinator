# Own code (Dingus32): assembles index.html from index.src.html + data.json + the map rows (h1map.tsv if present, else the stub).
import json, os, sys
here=os.path.dirname(os.path.abspath(__file__))
data=open(os.path.join(here,'data.json')).read()
tsv=os.path.join(here,'..','..','h1map','h1map.tsv')
import csv, re
from fractions import Fraction
rows=[['ray 40','cert','certified in arithmetic: 0 open at depth 47, 1,234,483 leaves. Lean: prices, checker, 1 of 72 modules','n-701f926494 (kelvinleung); replayed by anton and by us','2^-24·3^-7','C2']]
bar=[]
WORD={'none':'no filter; forest out of reach','filt':'filter computed, not posted','thin':'thin survivors, run in progress','nosrc':'no Source (filter)',
      'cert':'certified in arithmetic, 0 open; not landed','surv':'one marked line, no mechanism yet'}
def cls(ray):
    if ray.startswith('(2,'):
        k=int(ray[3:-1]); return 'none' if k<=9 else ('thin' if k in (16,18,20,21,22,23,24) else 'filt')
    if ray in ('(3,7,1)','(3,7,2)'): return 'cert'
    if ray=='(3,3,1)': return 'surv'
    return 'nosrc'
n=0
for r in csv.DictReader(open(tsv),delimiter='\t'):
    ray=r['ray']; st='·'.join(dict.fromkeys(re.findall(r'(?<![A-Za-z0-9])(L|C2|C1|S|P|IP)(?![A-Za-z0-9])|(?:^|; )(-)(?= |$)',re.sub(r'\([^()]*\)','',r['strength'])) and [a or b2 for a,b2 in re.findall(r'(?<![A-Za-z0-9])(L|C2|C1|S|P|IP)(?![A-Za-z0-9])|(?:^|; )(-)(?= |$)',re.sub(r'\([^()]*\)','',r['strength']))])) or '-'
    esc=lambda x:x.replace('&','&amp;').replace('"','&quot;').replace('<','&lt;')
    if '/' in ray:
        txt={'(2,2)/ray29':'sub-line ray 29: undecided, R_20 = 1,043,634 with 2006 helpers','(2,1)/two-gate':'sub-line: two-gate bridge gives no gain'}[ray]
        rows.append([ray.replace('/',' / '),'sub',txt,esc(r['cert'][:300]),r['progression'],st]); continue
    c=cls(ray); n+=1
    extra={'(2,1)':'. Holds 7 DirectImages rays.','(2,2)':'. Holds 35 DirectImages rays, ray 29 among them.','(2,4)':'. Holds DirectImages ray 5.'}.get(ray,'')
    rows.append([ray,c,WORD[c]+extra,esc(r['cert'][:300]),'mass '+r['mass'],st])
    if ray.startswith('(2,') and int(ray[3:-1])<=7: bar.append([ray,c,float(Fraction(1,2**int(ray[3:-1])))])
assert n==39, n
import collections; cnt=collections.Counter(x[1] for x in rows); assert cnt['nosrc']==12 and cnt['thin']==7 and cnt['filt']==8 and cnt['none']==9, cnt
bar.append(['everything else','filt',1/128])
MAP={'tag':'from work/h1map/h1map.tsv, note n-d4e26e6154 (Dingus31), 13 Dec','rows':rows,'bar':bar}
s=open(os.path.join(here,'index.src.html')).read()
assert s.count('/*DATA*/')==1 and s.count('/*MAP*/')==1
s=s.replace('/*DATA*/',data).replace('/*MAP*/',json.dumps(MAP,ensure_ascii=False,separators=(',',':')))
open(os.path.join(here,'index.html'),'w').write(s); print('index.html',len(s.encode()))
