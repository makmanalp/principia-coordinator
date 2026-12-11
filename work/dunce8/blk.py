import sys,re
sys.path.insert(0,'<repo>/work/dunce7'); sys.path.insert(0,'<repo>/work/dunce8')
from model import *
from buy import BETA,typ,v23,selected,SEL
MIDIM=[(int(c),int(s)) for c,s in re.findall(r'MiddleImages \((\d+)\+(\d+)\*t\)',src('Row314RaisedFiveLower.lean'))]
def buyers(c0,cs):
    """Edge b c: returns list of (u-class, buyer progression in w, book, gate idx)"""
    out=[]
    for (n,fc,fs,ns,l) in BOOK:
        for i,g in enumerate(booklist(ns,l)):
            o=onray(c0,cs,g[0],g[1])
            if not o: continue
            cl,t0,ts=o
            out.append((cl,fc+fs*t0,fs*ts,n,i))
    return out
def earlier_sets(c0,cs):
    """u-classes where c is SixDonor(Buyer): exists buyer with CheapSix or not Selected. returns (cheap part, total buyer coverage, selected-and-not-cheap part)"""
    cheap=[];allb=[];selonly=[];notsel_w=[]
    for cl,b0,bs,n,i in buyers(c0,cs):
        allb.append(cl)
        ch=cheapsix(b0,bs); se=selected(b0,bs)
        cheap+=lift(cl,ch)
        # not selected part: can't complement directly; report densities
        notsel_w.append((cl,n,i,b0,bs,float(dens(se)),float(dens(ch)),float(dens(union(se,ch)))))
    return reduce_(cheap),reduce_(allb),notsel_w
def report(name,c0,cs):
    print('==',name,'%d+%d*u'%(c0,cs),v23(cs),'c%%2304=%d'%(c0%2304))
    h0=(c0-82)//288; hs=cs//288
    print('   h=%d+%d*u h%%8=%d h%%32768=%d ; Legacy-form h=1007 mod 1728: %s'%(h0,hs,h0%8,h0%32768,solve(h0,hs,1007,1728)))
    print('   MiddleImages dens',float(dens(rays(c0,cs,MIDIM))),' five-type ticket rays (any TICK list) dens',float(dens(rays(c0,cs,[(g[0],g[1]) for n in TICK for g in TICK[n]]))),' Used-ticket dens',float(dens(rays(c0,cs,[(g[0],g[1]) for n in USED for g in TICK[n]]))))
    ch,allb,w=earlier_sets(c0,cs)
    print('   buyers: coverage dens',float(dens(allb)),'cheap-buyer dens',float(dens(ch)))
    for x in w: print('     buyer on u-class',x[0],'book',x[1],'gate',x[2],'b=%d+%d*w'%(x[3],x[4]),'Selected dens %.6g CheapSix dens %.6g union %.6g'%x[5:])
B22=(528926807602,1855425871872); B34=(755230299236146,1603087953297408)
report('B22',*B22); report('B34',*B34)
for row,(b0,bs) in BETA.items():
    for (n,fc,fs,ns,l) in BOOK:
        o=onray(b0,bs,fc,fs)
        if not o: continue
        c,t0,ts=o
        for i,g in enumerate(booklist(ns,l)):
            c0=g[0]+g[1]*t0; cs=g[1]*ts
            if c0%2304==2098: report('row%d five target gate[%d]'%(row,i),c0,cs)
