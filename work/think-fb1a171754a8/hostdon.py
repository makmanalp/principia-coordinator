import re,glob,json,sys,math
L='host/'
G=re.compile(r'⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩')
def defs(pat):
    d={}
    for f in sorted(glob.glob(L+pat)):
        for line in open(f,encoding='utf8'):
            m=re.match(r'def (\S+) : List \S+ := ',line)
            if m: d[m.group(1)]=[(int(a),int(b)) for a,b,_,_ in G.findall(line)]
    return d
def fam(pat,ctorfile,ctorre):
    d=defs(pat)
    used=set(re.findall(ctorre,open(L+ctorfile,encoding='utf8').read()))
    print(pat,'defs',len(d),'used',len(used),'missing',len(used-set(d)),file=sys.stderr)
    s=set()
    for n in used&set(d):
        for c,sl in d[n]: s.add((sl,c%sl))
    return sorted(s)
old=json.load(open('../footprints/donors.json'))
foot=fam('Row314FootData[0-9]*.lean','Row314FootData.lean',r'CompanionBook (\S+)')
cheap=fam('Row314JointCheapData*.lean','Row314JointCheapCatalog.lean',r'Known (\S+)')
inter=fam('Row314InteriorBooks*.lean','Row314JointInteriorCore.lean',r'PathData (\S+)')
for n,a,b in (('Foot',foot,old['Foot']),('ExtraCheap',cheap,old['ExtraCheap']),('Interior',inter,old['InteriorDonors'])):
    print(n,len(a),'same as old bundle:',[list(x) for x in a]==b)
books=defs('Row314JointCheapData*.lean')
# Called
paired=re.findall(r'Paired ⟨(\d+),(\d+)⟩ (\S+)',open(L+'Row314FootCallerCheapCatalog.lean',encoding='utf8').read())
print('Paired',len(paired),'missing books',[b for _,_,b in paired if b not in books])
called=set(); 
for fc,fs,bk in paired:
    fc=int(fc);fs=int(fs)
    for S,C in foot:
        g=math.gcd(fs,S)
        if (C-fc)%g: continue
        m=S//g
        u0=((C-fc)//g*pow(fs//g,-1,m))%m if m>1 else 0
        for gc,gs in books[bk]:
            called.add((gs*m,(gc+gs*u0)%(gs*m)))
print('Called congruences',len(called),'moduli',len({s for s,_ in called}))
# DirectSupport
ds=[(int(b),int(a)%int(b)) for a,b in re.findall(r'Donors \((\d+)\+(\d+)\*t\)',open('Row314DirectSupport.lean',encoding='utf8').read())]
print('DirectSupport',len(ds))
# VirtualLocalRays
vl=set()
for bk,a,d in re.findall(r'Used (\S+) (\d+) (\d+)',open('Row314VirtualLocalRays.lean',encoding='utf8').read()):
    a=int(a);d=int(d)
    for gc,gs in books[bk]: vl.add((gs*d,(gc+gs*a)%(gs*d)))
print('VirtualLocal',len(vl))
# all inside ExtraCheap?
cs={}
for S,C in cheap: cs.setdefault(S,set()).add(C)
def inside(S,C): return any(S%S0==0 and C%S0 in c for S0,c in cs.items())
print('Called in ExtraCheap:',all(inside(*x) for x in called),' DS:',all(inside(*x) for x in ds),' VL:',all(inside(*x) for x in vl))
def dens(xs):
    # crude upper bound: sum 1/S
    return sum(1/S for S,_ in xs)
print('sum 1/S: ExtraCheap %.3e Called %.3e DS %.3e VL %.3e Interior %.3e'%(dens(cheap),dens(called),dens(ds),dens(vl),dens(inter)))
json.dump({'InteriorDonors':[list(x) for x in inter],'Called':sorted(called),'DirectSupport':sorted(set(ds)),'VirtualLocal':sorted(vl)},open('hosted_donors.json','w'))
