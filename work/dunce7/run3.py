import sys,os,json,functools
print=functools.partial(print,flush=True)
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from model import *
from run1 import ROWS
from run2 import cheap_w
def v23(n):
    a=0
    while n%2==0: n//=2;a+=1
    b=0
    while n%3==0: n//=3;b+=1
    return '2^%d*3^%d'%(a,b) if n==1 else str(n)
def seedw(x0,xs):
    """witnesses for Rebooked.Shield seed on the whole progression (class (1,0)) if any"""
    out=[]
    for (g,n,i) in LEGG:
        if solve(x0,xs,g[0],g[1])==ALL: out.append(('LegacyH1',n,i,g[0],g[1])); break
    for (g,n,i) in FOOTG:
        if solve(x0,xs,g[0],g[1])==ALL: out.append(('Foot',n,i,g[0],g[1])); break
    for n in CHOSEN:
        for i,g in enumerate(WIDEL[n]):
            o=onray(x0,xs,g[0],g[1])
            if o and o[0]==ALL: out.append(('Needed',n,i,g[0],g[1],'t=%d+%d*u'%(o[1],o[2])))
    return out
def fivedonor(x0,xs):
    return inter(mod(x0,xs,2304,2098),rays(x0,xs,[(g[0],g[1]) for n in USED for g in TICK[n]]))
MIDIM=[(int(c),int(s)) for c,s in re.findall(r'MiddleImages \((\d+)\+(\d+)\*t\)',src('Row314RaisedFiveLower.lean'))]
PIECES={7:(252,3888),22:(218,768),42:(7884,104976),25:(8056,746496),34:(19537,41472)}
res={}
for v,(t0,tm) in PIECES.items():
    r=ROWS[v]; P={}
    for nm in 'BDE':
        c=r[nm.lower()]+r[nm.lower()+'s']*t0; s=r[nm.lower()+'s']*tm; P[nm]=(c,s)
    shD=shield(*P['D'],2); shE=shield(*P['E'],2); shB=shield(*P['B'],2)
    J=inter(shD,shE)
    print('== row',v,'piece t=%d+%d*u'%(t0,tm))
    print('  B=%d+%d*u (%s) shield %.6g ; fivedonor %.4g middleimages %.4g edge-target %.4g cheapedge %.4g; B%%2304=%d'%(P['B'][0],P['B'][1],v23(P['B'][1]),float(dens(shB)),float(dens(fivedonor(*P['B']))),float(dens(rays(*P['B'],MIDIM))),float(dens(edge_target(*P['B']))),float(dens(cheapedge(*P['B']))),P['B'][0]%2304))
    for nm,sh in (('D',shD),('E',shE)):
        print('  %s=%d+%d*u (%s) shield dens %s = %.6g, classes %d; seed %s'%(nm,P[nm][0],P[nm][1],v23(P[nm][1]),dens(sh),float(dens(sh)),len(sh),seedw(*P[nm])[:3]))
    print('  joint D&E: dens %s = %.6g classes %d ; D==E sets %s'%(dens(J),float(dens(J)),len(J),shD==shE))
    res[v]=dict(piece=(t0,tm),forms={k:list(map(str,x)) for k,x in P.items()},joint=sorted([list(map(str,c)) for c in J],key=lambda c:int(c[0])),dens=str(dens(J)))
    # top joint classes with witnesses
    top=sorted(J)[:4]
    wD=cheap_w(*P['D']); wE=cheap_w(*P['E'])
    for cl in top:
        print('   class u = %d mod %s'%(cl[1],v23(cl[0])))
        for nm,w in (('D',wD),('E',wE)):
            hit=[x for x in w if cl[0]%x[0][0]==0 and cl[1]%x[0][0]==x[0][1]]
            for x in hit[:1]:
                # explicit forms on this class: u=cl[1]+cl[0]*w
                c0=P[nm][0]+P[nm][1]*cl[1]; cs=P[nm][1]*cl[0]
                bk=[b for b in BOOK if b[0]==x[1]][0]; g=booklist(bk[3],bk[4])[x[4]]
                assert (c0-g[0])%g[1]==0 and cs%g[1]==0
                p0=(c0-g[0])//g[1]; ps=cs//g[1]
                b0=bk[1]+bk[2]*p0; bs=bk[2]*ps
                d=dict(helper='%d+%d*w'%(c0,cs),book='Row314CarrySix.Book.%s'%bk[0],gatelist='Row314%s.%s[%d]'%(bk[3],bk[4],x[4]),gate='%d+%d*p'%(g[0],g[1]),param='%d+%d*w'%(p0,ps),buyer='%d+%d*w'%(b0,bs),buyerform='%d+%d*p'%(bk[1],bk[2]))
                if x[5]=='used':
                    tk=TICK[x[6]][x[7]]; assert (b0-tk[0])%tk[1]==0 and bs%tk[1]==0 and b0>=tk[0] and b0%4608==946 and bs%4608==0
                    d['receipt']='SixDonor via Used %s[%d] = %d+%d*q, q=%d+%d*w'%(x[6],x[7],tk[0],tk[1],(b0-tk[0])//tk[1],bs//tk[1])
                else: d['receipt']=str(x[5:])
                print('     ',nm,d)
json.dump(res,open('pieces.json','w'))
print('lowfail',len(LOWFAIL))
