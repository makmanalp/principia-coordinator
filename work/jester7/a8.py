import sys; sys.path.insert(0,"<repo>/work/jester7")
from orc import *
import orc
tot=sum(Fr(x['dens'][0],x['dens'][1])/x['m'] for x in R)
foot=mu([(x['r'],x['m']) for x in R])
corr=Fr(0)
allR=list(R)
for i,x in enumerate(allR):
    for y in allR[:i]:
        c=meet((x['r'],x['m']),(y['r'],y['m']))
        if not c: continue
        parts=[]
        for g in (x,y):
            orc.R[:]=[g]
            F,Sh,_=classes_t(c[0],c[1]); parts.append(mu(Sh))
        orc.R[:]=[x,y]
        F,Sh,_=classes_t(c[0],c[1]); u=mu(Sh)
        inter=parts[0]+parts[1]-u
        print(x['name'],y['name'],'overlap density',Fr(1,c[1]),'shares',parts,'union',u,'both',inter)
        corr+=inter/c[1]
orc.R[:]=allR
sh=tot-corr
print('Foot',foot,float(foot)); print('Shield',sh,float(sh)); print('nonShield/Foot',1-sh/foot,float(1-sh/foot)); print('Shield/Foot',sh/foot,float(sh/foot))
# five tower gates vs 20 others
tw={'b729_54','b6561_858','b2187_674','b243_203','b19683_12894'}
for lab,sel in (('tower5',[x for x in R if x['name'] in tw]),('other20',[x for x in R if x['name'] not in tw])):
    f=sum(Fr(1,x['m']) for x in sel); s=sum(Fr(x['dens'][0],x['dens'][1])/x['m'] for x in sel)
    print(lab,'foot(sum)',float(f),'shield(sum)',float(s),'share',float(s/f))
