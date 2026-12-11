import sys,re
sys.path.insert(0,'<repo>/work/dunce7'); sys.path.insert(0,'<repo>/work/dunce8')
from model import *
from buy import BETA,typ,v23
NM={}
for n in TICK:
    m=re.match(r'(tickets|replace)(\d+)_(\d+)$',n)
    if m: NM.setdefault((int(m.group(2)),int(m.group(3))),[]).append(n)
print('ticket lists',len(TICK),'named',len(NM))
for row,(b0,bs) in BETA.items():
    for (n,fc,fs,ns,l) in BOOK:
        o=onray(b0,bs,fc,fs)
        if not o: continue
        c,t0,ts=o
        for i,g in enumerate(booklist(ns,l)):
            c0=g[0]+g[1]*t0; cs=g[1]*ts
            if c0%576!=82: continue
            z0=(c0-82)//576; zs=cs//576
            hits=[(M,r,nm) for (M,r),nms in NM.items() for nm in nms if zs%M==0 and z0%M==r]
            part=[(M,r) for (M,r) in NM if zs%M!=0 and (z0-r)%gcd(zs,M)==0]
            print('row',row,'gate',i,'z=%d+%d*w'%(z0,zs),'z%%729=%d'%(z0%729),'full-lists',hits,'partial',len(part))
            for M,r,nm in hits:
                for tk in TICK[nm]:
                    # ticket list raw tuple
                    print('    ',nm,tk, 'types',[a for a,_ in typ(tk[0],tk[1])],'slope/576M=%.4g'%(tk[1]/(576*M)))
