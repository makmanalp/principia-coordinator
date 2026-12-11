import sys,re,functools
print=functools.partial(print,flush=True)
sys.path.insert(0,'<repo>/work/dunce7'); sys.path.insert(0,'<repo>/work/dunce8')
from model import *
from buy import BETA,typ,v23
D8='<repo>/work/dunce8/lean/'
INTC=[(int(c),int(s)) for c,s in re.findall(r'have eq : 82\+288\*h=(\d+)\+(\d+)\*\(h/\d+\)',src('Row314ConditionalInteriorPaid.lean'))]
def hrays(fn,key):
    line=[l for l in open(D8+fn,encoding='utf8') if l.startswith('def '+key)][0]
    return [(82+288*int(a),288*int(m)) for a,m in re.findall(r'h=(\d+)\+(\d+)\*t',line)]
CHEAP=hrays('Row314CheapOne.lean','Cheap'); SPL=hrays('Row314CheapOneSplice.lean','Splice')
print('interior cells',len(INTC),'cheap',len(CHEAP),'splice',len(SPL))
def checked(c0,cs): return union(rays(c0,cs,INTC),rays(c0,cs,CHEAP),rays(c0,cs,SPL))
def trans_targets(c0,cs):
    out=[]
    for (n,fc,fs,l) in REG:
        o=onray(c0,cs,fc,fs)
        if not o: continue
        cl,t0,ts=o
        for i,g in enumerate(INTL[l]):
            out.append((n,cl,i,g[0]+g[1]*t0,g[1]*ts))
    return out
def fl(x): return '%.6g'%float(x)
for row,(b0,bs) in BETA.items():
    print('=== row',row)
    for (n,fc,fs,ns,l) in BOOK:
        o=onray(b0,bs,fc,fs)
        if not o: continue
        c,t0,ts=o
        for i,g in enumerate(booklist(ns,l)):
            c0=g[0]+g[1]*t0; cs=g[1]*ts
            if c0%576!=82: print(' gate',i,'%d+%d*u'%(c0,cs),'not own-one: c%2304=',c0%2304); continue
            ck=checked(c0,cs); it=rays(c0,cs,INTC); sh=shield(c0,cs,2)
            print(' gate',i,'%d+%d*u'%(c0,cs),'h%%2=%d'%(((c0-82)//288)%2),'Checked dens',dens(ck),fl(dens(ck)),'(interior %s cheap %s splice %s)'%(fl(dens(it)),fl(dens(rays(c0,cs,CHEAP))),fl(dens(rays(c0,cs,SPL)))),'classes',sorted(ck)[:6],'| in Shield now',fl(dens(sh)),'| Checked or Shield',fl(dens(union(ck,sh))))
            for cellc,cells in INTC:
                o2=onray(c0,cs,cellc,cells)
                if o2: print('     interior cell %d+%d*t on u-class %s t=%d+%d*w'%(cellc,cells,o2[0],o2[1],o2[2]))
            tt=trans_targets(c0,cs)
            own=[x for x in tt if x[3]%576==82]
            print('     registered-form hits: receipts',len(tt),'own-one receipts',len(own))
            for x in own[:8]: print('       own-one receipt',x, 'checked',fl(dens(checked(x[3],x[4]))),'shield',fl(dens(shield(x[3],x[4],2))))
