import re,glob,json,sys,os
L='<scratch>/row314b/Collatz/Community/Ledger/'
G=re.compile(r'⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩')
def fam(pat,ctorfile,ctorre):
    defs={}
    for f in sorted(glob.glob(L+pat)):
        for line in open(f,encoding='utf8'):
            m=re.match(r'def (\S+) : List \S+ := ',line)
            if m: defs[m.group(1)]=[(int(a),int(b)) for a,b,_,_ in G.findall(line)]
    used=set(re.findall(ctorre,open(L+ctorfile,encoding='utf8').read()))
    miss=used-set(defs); extra=set(defs)-used
    print(pat,'defs',len(defs),'used',len(used),'missing',len(miss),'unused',len(extra),file=sys.stderr)
    s=set()
    for n in used&set(defs):
        for c,sl in defs[n]: s.add((sl,c%sl))
    return sorted(s)
out={}
out['Foot']=fam('Row314FootData[0-9]*.lean','Row314FootData.lean',r'CompanionBook (\S+)')
out['OwnOneDonors']=fam('Row314JointOwnOneData*.lean','Row314JointOwnOneDonors.lean',r'Accepted (\S+)')
out['ExtraCheap']=fam('Row314JointCheapData*.lean','Row314JointCheapCatalog.lean',r'Known (\S+)')
out['InteriorDonors']=fam('Row314InteriorBooks*.lean','Row314JointInteriorCore.lean',r'PathData (\S+)')
for k,v in out.items(): print(k,len(v),'congruences; slopes',len({s for s,_ in v}),file=sys.stderr)
json.dump(out,open('donors.json','w'))
