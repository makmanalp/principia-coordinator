# Per Foot subclass: which hops are needed (pure deletion). Dunce11
import json,sys,collections
from fractions import Fraction as Fr
sys.path.insert(0,"<repo>/work/dunce11"); from loops import *
SUBS=json.load(open('subs.json'))
E=int(sys.argv[1]); out={}
cellshare={87:.172,97:.136,1951:.070,1988:.049,2007:.031}
for nd in [87,97,1951,1988,2007]:
    b0,M=SUBS[str(nd)]['cell']; node=N[nd]
    dens=[Fr(1,g[1]) for (g,j,b,p) in node['edges']]; r1=float(dens[0]/sum(dens))
    subs=[x for x in SUBS[str(nd)]['subs'] if 'foot' in x[2]]
    tot=sum(Fr(M,x[1]) for x in subs)
    line=[]; rows=[]
    for e in E and range(0,E+1,4) or [0]:
        acc=collections.Counter()
        for f0,MF,k in subs:
            u0=(f0-b0)//M; st=MF//M
            for w in range(1<<e):
                pat=tuple(shortest(states(nd,u0+st*w,st<<e)))
                key='merged' if not pat else 'drop1' if 1 not in pat else 'only1' if pat==(1,) else 'needs1'
                acc[key]+=Fr(M,MF<<e)/tot
                if e==0: rows.append((f0,MF,key,pat,float(Fr(M,MF)/tot)))
        line.append((e,{k:round(float(x),4) for k,x in acc.items()}))
    print('node',nd,'foot subclasses',len(subs),'C1 share of node terminal density %.4f'%r1,'cell E2 share',cellshare[nd])
    for l in line: print('   extra bits',l[0],l[1])
    rows.sort(key=lambda r:-r[4])
    for r in rows[:6]: print('      F=%d mod 2^%d*3^%d  share-of-node-Foot %.3f  %s hops %s'%(r[0],v(r[1],2),v(r[1],3),r[4],r[2],list(r[3])))
    out[nd]=rows
json.dump(out,open('footdrop.json','w'))
