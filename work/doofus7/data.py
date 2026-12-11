import re,glob,json
X='<repo>/work/amaretto18/src'
defs={}
for fn in sorted(glob.glob(X+'/*.lean')+glob.glob(X+'/fd/*.lean')):
    for line in open(fn,encoding='utf8'):
        m=re.match(r'def (\S+) : List (Gate|Receipt) := \[(.*)\]',line)
        if m:
            gs=[(int(c),int(s)) for c,s in re.findall(r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩',m.group(3))]
            defs.setdefault(m.group(1),[]).append((m.group(2),gs,fn.split('/')[-1]))
def get(name,kind):
    c=[g for k,g,f in defs[name] if k==kind]
    assert len(c)>=1,(name,kind)
    assert all(x==c[0] for x in c),name
    return c[0]
src=lambda f:open(X+'/'+f,encoding='utf8').read()
# Foot
FOOT=[]
for nm in re.findall(r'\| of\S+ : CompanionBook (\S+)',src('FootData.lean')):
    for c,s in get(nm,'Gate'): FOOT.append((s,c%s,nm))
# Interior donors
INT=[]
txt=src('Row314JointInteriorCore.lean')
pd=re.findall(r'PathData (\S+)',txt)
for nm in pd:
    if nm in defs and any(k=='Receipt' for k,_,_ in defs[nm]):
        for c,s in get(nm,'Receipt'): INT.append((s,c%s,nm))
INTNAMES=sorted({n for _,_,n in INT})
DIR=[(int(s),int(c)%int(s),'dir') for c,s in re.findall(r'Donors \((\d+)\+(\d+)\*t\)',src('Row314DirectSupport.lean'))]
VIRT=[]
for bk,a,d in re.findall(r'\| \S+ : Used (\S+) (\d+) (\d+)',src('Row314VirtualLocalRays.lean')):
    a=int(a);d=int(d)
    for c,s in get(bk,'Gate'): VIRT.append((s*d,(c+s*a)%(s*d),bk))
PAIRED=[]
for c,s,bk in re.findall(r'\| \S+ : Paired ⟨(\d+),(\d+)⟩ (\S+)',src('FCCat.lean')):
    PAIRED.append(((int(c),int(s)),get(bk,'Gate'),bk))
KNOWN=[]
for bk in re.findall(r'\| \S+ : Known (\S+)',src('Row314JointCheapCatalog.lean')):
    for c,s in get(bk,'Gate'): KNOWN.append((s,c%s,bk))
if __name__=='__main__':
    def v(n,p):
        e=0
        while n%p==0: n//=p; e+=1
        return e
    for nm,L in (('FOOT',FOOT),('INT',INT),('DIR',DIR),('VIRT',VIRT),('KNOWN',KNOWN)):
        print(nm,len(L),'books',len({x[2] for x in L}),'max v2',max(v(s,2) for s,_,_ in L),'max v3',max(v(s,3) for s,_,_ in L), 'other primes',any(s//2**v(s,2)//3**v(s,3)!=1 for s,_,_ in L))
    print('PAIRED',len(PAIRED),'gates',sum(len(g) for _,g,_ in PAIRED),'pathdata names',len(pd),len(set(pd)))
