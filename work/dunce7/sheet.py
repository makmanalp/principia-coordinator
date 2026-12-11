import sys,os,json,collections
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from model import *
from run1 import ROWS
from run2 import cheap_w
from run3 import v23
PIECES={22:(218,768),34:(19537,41472)}
for v,(t0,tm) in PIECES.items():
    r=ROWS[v]
    for nm in 'DE':
        c=r[nm.lower()]+r[nm.lower()+'s']*t0; s=r[nm.lower()+'s']*tm
        w=cheap_w(c,s)
        bybook=collections.defaultdict(list)
        for x in w: bybook[(x[1],x[4])].append(x)
        print('row',v,nm,'= %d+%d*u'%(c,s))
        for (bn,gi),xs in bybook.items():
            bk=[b for b in BOOK if b[0]==bn][0]; g=booklist(bk[3],bk[4])[gi]
            o=onray(c,s,g[0],g[1])
            cl=reduce_([x[0] for x in xs])
            print('   Book.%s gate %s.%s[%d]=%d+%d*p on u-class %s, p=%d+%d*u\', buyer=%d+%d*p ; cheap part dens %.6g of piece, %d classes, reasons %s, distinct ticket rays %d'%(bn,bk[3],bk[4],gi,g[0],g[1],o[0],o[1],o[2],bk[1],bk[2],float(dens(cl)),len(cl),dict(collections.Counter(x[5] for x in xs)),len(set(x[6:8] for x in xs))))
            if o[0]==ALL:
                b0=bk[1]+bk[2]*o[1]; bs=bk[2]*o[2]
                print('     buyer(u) = %d + %d*u  (%s)'%(b0,bs,v23(bs)))
                top=sorted(xs,key=lambda x:x[0])[:6]
                for x in top:
                    if x[5]=='used':
                        tk=TICK[x[6]][x[7]]; M,rr=x[0]
                        bb0=b0+bs*rr; q0=(bb0-tk[0])//tk[1]; qs=bs*M//tk[1]
                        assert tk[0]+tk[1]*q0==bb0 and (bs*M)%tk[1]==0
                        print('     u = %d mod %s : SixDonor, Used.b%s, %s[%d] = %d+%d*q, q = %d+%d*w'%(rr,v23(M),x[6],x[6],x[7],tk[0],tk[1],q0,qs))
                    else: print('     u = %d mod %s :'%(x[0][1],v23(x[0][0])),x[5:])
                md=collections.Counter()
                for (M,rr) in cl: md[M]+=1
                print('     classes per modulus:',{v23(M):n for M,n in sorted(md.items())[:12]})
