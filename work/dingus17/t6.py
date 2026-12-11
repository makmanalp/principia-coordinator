import sys; sys.path.insert(0,'<repo>/work/dingus17')
from part import *
def h3info(c):
    t=(c-244)//576; i=select(t); n=N[i]; u=(t-n['seed'])//n['period']
    return i,n,u
for b,c in [(1234,3700),(4690,14068)]:
    k,lv=leaves_of(b); l,u=lv[0]
    print('II leaf',l['book'],'source',l['const'],l['slope'],'k=',u,'gates',[(g,g[0]+g[1]*u,kind(g[0])) for g in l['gates']])
    i,n,uu=h3info(c)
    print('I node selected',i,'seed,period,fee',n['seed'],n['period'],n['fee'],'u=',uu,'edges',[(e,e[0]+e[1]*uu) for e in n['edges']])
    alts=[(l2['idx'],sorted(helpers(l2,u2))) for l2,u2 in leaves_of(c)[1]]
    print('alt nodes',alts)
# family scan: E callers b with gate 3b-2 and selected node of 3b-2 having primitive gate b
hits=[]
for tt in range(0,3000):
    b=82+288*tt
    k,lv=leaves_of(b)
    if not lv: continue
    l,u=lv[0]
    for c in helpers(l,u):
        if kind(c)=='h3':
            i,n,uu=h3info(c)
            prim=[e[0]+e[1]*uu for e in n['edges'] if e[4] is None]
            if b in prim: hits.append((b,c,cls314(b),c==3*b-2,i))
print(len(hits),'2-cycles (selected node) among first 3000 row-314 indices')
from collections import Counter
print(Counter((h[2],h[3]) for h in hits))
print(hits[:12])
print([h for h in hits if not h[3]][:10])
