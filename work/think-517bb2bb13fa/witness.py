# uncovered witnesses of the chain test at depth 29, per population class (CheapSix ray)
import sys,json
sys.path.insert(0,'<repo>/work/think-517bb2bb13fa')
from dy import *
S=sys.argv[1]
raw=json.load(open(S+'/d9_pop.json')); cl=json.load(open(S+'/d9_popcl.json'))
unc=json.load(open(S+'/c29_chain.json'))['unc']
U=sorted(r for r,m,c in unc); print('uncovered residues mod 2^29:',len(U),'smallest j:',U[:8])
srcof={}
for r,mm,s in raw: srcof.setdefault((r,mm.bit_length()-1),s)
per={}
for (r,k) in map(tuple,cl): per[(r,k)]=0
bymod={}
for (r,k) in per: bymod.setdefault(k,{})[r]=(r,k)
for u in U:
    for k,d in bymod.items():
        key=d.get(u&((1<<k)-1))
        if key: per[key]+=1; break
full=[(k,r) for (r,k),c in per.items() if c==1<<(29-k)]
none=[(k,r) for (r,k),c in per.items() if c==0]
part=[(k,r,c) for (r,k),c in per.items() if 0<c<1<<(29-k)]
print('population classes',len(per),'fully covered',len(none),'partly',len(part),'wholly uncovered',len(full))
print('wholly uncovered: residues',sum(1<<(29-k) for k,r in full),' partly: uncovered residues',sum(c for k,r,c in part))
full.sort()
for k,r in full[:12]:
    s=srcof.get((r,k)); print('  j=%d mod 2^%d'%(r,k),'ticket',s[1].split('.')[-1] if s else None,(s[2],s[3]) if s else '')
json.dump({'wholly':[(r,k) for k,r in full],'partly':[(r,k,c) for k,r,c in part]},open('witness29.json','w'))
