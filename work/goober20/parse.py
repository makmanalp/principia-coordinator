import re,os,sys,json,glob
D=sys.argv[1]
lists={}   # (ns,name)->list of (C,S)
byname={}
ctors={}   # inductive fullname -> list of (formOrNone, listref, ns, opens)
gate=re.compile(r'⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩')
for f in sorted(glob.glob(D+'/*.lean')):
    t=open(f,errors='replace').read()
    m=re.search(r'^namespace (\S+)',t,re.M)
    ns=m.group(1).replace('CollatzConjecture.','') if m else ''
    opens=re.findall(r'^open ([^\n(]+?)(?:\s*\(|$)',t,re.M)
    opens=[o for line in opens for o in line.split()]
    for m in re.finditer(r'^(?:private )?def (\S+) : List (\S+) :=\s*\[(.*?)\]\s*$',t,re.M|re.S):
        gs=[(int(a),int(b)) for a,b,_,_ in gate.findall(m.group(3))]
        lists[(ns,m.group(1))]=gs; byname.setdefault(m.group(1),[]).append(ns)
    for m in re.finditer(r'^inductive (\S+) : ([^\n]*?) where\n((?:\s*\|[^\n]*\n)+)',t,re.M):
        cs=[]
        for line in m.group(3).split('\n'):
            mm=re.match(r'\s*\| \S+ : \S+ (?:⟨(\d+),(\d+)⟩ )?(\S+)\s*$',line)
            if mm: cs.append(((int(mm.group(1)),int(mm.group(2))) if mm.group(1) else None, mm.group(3)))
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
for k in sys.argv[2:]:
    c=ctors[k]; out[k]=[(f,resolve(r,c['ns'],c['opens']),r) for f,r in c['cs']]
    print(k,len(out[k]),sum(len(x[1]) for x in out[k]),file=sys.stderr)
json.dump(out,open(os.path.join(os.path.dirname(D.rstrip('/')),'data.json'),'w'))
