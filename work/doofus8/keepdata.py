# Build Keep / Extra class data for companion-five callers. Doofus8 (parser adapted from work/goober20/parse.py)
import re,os,sys,json,glob
D='<scratch>/g20/lean'
lists={};byname={};ctors={}
gate=re.compile(r'⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩')
txt={}
for f in sorted(glob.glob(D+'/*.lean')):
    t=open(f,errors='replace').read()
    m=re.search(r'^namespace (\S+)',t,re.M)
    ns=m.group(1).replace('CollatzConjecture.','') if m else ''
    txt[os.path.basename(f)[:-5]]=(ns,t)
    opens=re.findall(r'^open ([^\n(]+?)(?:\s*\(|$)',t,re.M)
    opens=[o for line in opens for o in line.split()]
    for m in re.finditer(r'^(?:private )?def (\S+) : List (\S+) :=\s*\[(.*?)\]\s*$',t,re.M|re.S):
        gs=[(int(a),int(b)) for a,b,_,_ in gate.findall(m.group(3))]
        lists[(ns,m.group(1))]=gs; byname.setdefault(m.group(1),[]).append(ns)
    for m in re.finditer(r'^inductive (\S+) : ([^\n]*?) where\n((?:\s*\|[^\n]*\n)+)',t,re.M):
        cs=[]
        for line in m.group(3).split('\n'):
            mm=re.match(r'\s*\| \S+ : \S+ (?:⟨(\d+),(\d+)⟩ )?(\S+)(?: (\d+) (\d+))?\s*$',line)
            if mm: cs.append(((int(mm.group(1)),int(mm.group(2))) if mm.group(1) else None, mm.group(3),(int(mm.group(4)),int(mm.group(5))) if mm.group(4) else None))
        if cs: ctors[ns+'.'+m.group(1)]=dict(cs=cs,ns=ns,opens=opens)
def resolve(ref,ns,opens):
    if '.' in ref:
        n,name=ref.rsplit('.',1)
        if (n,name) in lists: return lists[(n,name)]
    else:
        name=ref
        if (ns,name) in lists: return lists[(ns,name)]
        for o in opens:
            if (o,name) in lists: return lists[(o,name)]
    c=byname.get(ref.rsplit('.',1)[-1],[])
    if len(c)==1: return lists[(c[0],ref.rsplit('.',1)[-1])]
    raise KeyError((ref,ns,c))
out={}
for k in ['Row314FootCallerCheap.Paired','Row314VirtualLocalRays.Used']:
    c=ctors[k]; out[k]=[(f,resolve(r,c['ns'],c['opens']),r,ad) for f,r,ad in c['cs']]
    print(k,len(out[k]),sum(len(x[1]) for x in out[k]))
# cells with limits
cells=[]
for name,(ns,t) in txt.items():
    if ns in('Row314StratDirect','Row314StratDirectMore','Row314VirtualLocalRays'):
        for m in re.finditer(r'\(grow : (\d+) ?≤ ?price A X G \(2098\+2304\*\((\d+)\+(\d+)\*z\)\)\) : Cells A X G',t):
            cells.append((int(m.group(2)),int(m.group(3)),int(m.group(1)),ns))
print('cells',len(cells))
out['cells']=cells
out['direct']=[(int(a),int(b)) for a,b in re.findall(r'Donors \((\d+)\+(\d+)\*t\)',txt['Row314DirectSupport'][1])]
print('direct',len(out['direct']))
# batch callers
bt=txt['Row314DirectChainPriceTable'][1]
out['batch']=[(int(a),int(p2),int(p3)) for a,p2,p3 in re.findall(r'^\s*⟨⟨(\d+), 2\^(\d+)\*3\^(\d+)⟩, \d+, \[',bt,re.M)]
print('batch',len(out['batch']))
json.dump(out,open('<scratch>/d8keep.json','w'))
