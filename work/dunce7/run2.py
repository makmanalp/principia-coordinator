import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from model import *
from run1 import ROWS
def trans_any(x0,xs):
    out=[]
    for (n,fc,fs,l) in REG:
        for i,g in enumerate(INTL[l]):
            o=onray(x0,xs,g[0],g[1])
            if o: out.append((o[0],n,i))
    return out
def cheap_w(x0,xs):
    """witness list: (u-class, book, gate idx, reason, detail)"""
    out=[]
    for (n,fc,fs,ns,l) in BOOK:
        for i,g in enumerate(booklist(ns,l)):
            o=onray(x0,xs,g[0],g[1])
            if not o: continue
            c,t0,ts=o
            b0,bs=fc+fs*t0,fs*ts
            if not mod(b0,bs,4608,946): continue
            for un in USED:
                for j,tk in enumerate(TICK[un]):
                    o2=onray(b0,bs,tk[0],tk[1])
                    if o2:
                        for cl in lift(c,[o2[0]]): out.append((cl,n,ns,l,i,'used',un,j))
            for (n2,fc2,fs2,ns2,l2) in BOOK:
                for j,g2 in enumerate(booklist(ns2,l2)):
                    o2=onray(b0,bs,g2[0],g2[1])
                    if o2:
                        for cl in lift(c,[o2[0]]): out.append((cl,n,ns,l,i,'edge',n2,j))
            for j,(G,S) in enumerate(SIXIM):
                o2=onray(b0,bs,G,S)
                if o2:
                    for cl in lift(c,[o2[0]]): out.append((cl,n,ns,l,i,'siximg',j,0))
    return out
if __name__=='__main__':
    PIECES={7:(252,3888),22:(218,768),42:(7884,104976),25:(8056,746496),34:(19537,41472)}
    for v,(t0,tm) in PIECES.items():
        r=ROWS[v]
        for nm in 'BDE':
            c=r[nm.lower()]+r[nm.lower()+'s']*t0; s=r[nm.lower()+'s']*tm
            ta=trans_any(c,s)
            w=cheap_w(c,s)
            sh=shield(c,s,2)
            mods=sorted(set(k[0] for k in sh))
            print('row',v,nm,'trans-target classes',len(ta),'dens',float(dens(reduce_([x[0] for x in ta]))),'| cheap witnesses',len(w),'reduced classes',len(reduce_([x[0] for x in w])),'| shield classes',len(sh),'moduli',[divs(m)[-1] and (len(bin(m&-m))-3, m//(m&-m)) for m in mods][:8],flush=True)
            import collections
            print('    reasons',dict(collections.Counter(x[5] for x in w)),'books',len(set(x[1] for x in w)))
