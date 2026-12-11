import sys,re,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from model import *
srcb=open(L+'TwoHelperBook.lean',encoding='utf8').read()
ROWS=[]
for m in re.finditer(r'⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(true|false),(true|false),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩',srcb):
    g=m.groups(); ROWS.append(dict(b=int(g[0]),bs=int(g[1]),d=int(g[2]),ds=int(g[3]),e=int(g[4]),es=int(g[5])))
assert len(ROWS)==46
DEPTH=2
if __name__=='__main__':
    # validation: Kelvin Ray3 D,E and Ray7 D
    for nm,(c,s) in {'Ray3D':(7336584688547267218,25271367137715290112),'Ray3E':(58692677508378137746,202170937101722320896),'Ray7D':(632549744414866,1521681143169024)}.items():
        print(nm,'shield dens',float(dens(shield(c,s,DEPTH))),'rebooked',float(dens(rebooked(c,s,DEPTH))),'foot',float(dens(foot(c,s))))
    PIECES={7:(252,3888),22:(218,768),42:(7884,104976),25:(8056,746496),34:(19537,41472)}
    for v,(t0,tm) in PIECES.items():
        r=ROWS[v]
        for nm in 'BDE':
            c=r[nm.lower()]+r[nm.lower()+'s']*t0; s=r[nm.lower()+'s']*tm
            f=foot(c,s); rb=rebooked(c,s,DEPTH); ce=cheapedge(c,s); di=direct(c,s); sh=shield(c,s,DEPTH)
            print(flush=True,*('row',v,nm,c,s,'| foot %.4g rebooked %.4g (legacy %.4g needed %.4g) direct %.4g cheapedge %.4g edge-any %.4g SHIELD %.6g'%tuple(map(float,(dens(f),dens(rb),dens(legacy(c,s)),dens(needed(c,s)),dens(di),dens(ce),dens(edge_target(c,s)),dens(sh))))),)
    print('lowfail',len(LOWFAIL))
