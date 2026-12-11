import sys,os,re,glob,functools
print=functools.partial(print,flush=True)
sys.path.insert(0,'<repo>/work/dunce7')
from model import *
HERE=os.path.dirname(os.path.abspath(__file__))
SEL=[]
for fn in sorted(glob.glob(HERE+'/lean/SWF*.lean')):
    for line in open(fn,encoding='utf8'):
        m=re.match(r'\s*\| \w+ \(z : ℕ\) : Part\d+ \((\d+)\+(\d+)\*z\)',line)
        if m: SEL.append((int(m.group(1)),int(m.group(2))))
def v23(n):
    a=0
    while n%2==0: n//=2;a+=1
    b=0
    while n%3==0: n//=3;b+=1
    return '2^%d*3^%d'%(a,b) if n==1 else '%d*2^%d*3^%d'%(n,a,b)
def selected(x0,xs):
    assert (x0-946)%4608==0 and xs%4608==0
    return rays((x0-946)//4608,xs//4608,SEL)
def typ(c0,cs):
    out=[]
    for nm,m,v in (('one',576,82),('six',4608,946),('five',2304,2098)):
        cl=mod(c0,cs,m,v)
        if cl: out.append((nm,cl))
    return out
BETA={22:(18848780722,66119763456),34:(93448987570,198359290368)}
if __name__=='__main__':
    print('selected rays',len(SEL))
    for row,(b0,bs) in BETA.items():
        print('=== row',row,'beta=%d+%d*u'%(b0,bs),v23(bs))
        cs6=cheapsix(b0,bs); print(' cheapsix dens',float(dens(cs6)))
        sel=selected(b0,bs); print(' Selected dens',dens(sel),float(dens(sel)),sorted(sel)[:6])
        print(' Selected or CheapSix',float(dens(union(sel,cs6))),' Earlier(=CheapSix or not Selected) dens',1-float(dens(sel))+float(dens(inter(sel,cs6))))
        for (n,fc,fs,ns,l) in BOOK:
            o=onray(b0,bs,fc,fs)
            if not o: continue
            c,t0,ts=o
            gl=booklist(ns,l)
            print(' book',n,'form %d+%d*t'%(fc,fs),'u-class',c,'t=%d+%d*w'%(t0,ts),'gates',len(gl))
            for i,g in enumerate(gl):
                c0=g[0]+g[1]*t0; cs=g[1]*ts
                ty=typ(c0,cs)
                s='  gate[%d] %d+%d*w (%s) k=%d flag=%s ratio c/beta=%.4g types=%s'%(i,c0,cs,v23(cs),g[2],g[3],cs/(bs*c[0]),[(a,sorted(b)[:2]) for a,b in ty])
                for a,cl in ty:
                    if a=='one':
                        rb=rebooked(c0,cs,2); sh=shield(c0,cs,2)
                        s+=' | rebooked %.6g shieldCheapSix %.6g'%(float(dens(rb)),float(dens(sh)))
                        reg=[(rn,solve(c0,cs,rfc,rfs)) for (rn,rfc,rfs,rl) in REG if solve(c0,cs,rfc,rfs)]
                        if reg: s+=' | REG-source hits %s'%reg[:3]
                    if a=='six':
                        s+=' | cheapsix %.6g'%float(dens(cheapsix(c0,cs)))
                    if a=='five':
                        s+=' | edge-target(all) yes'
                print(s)
