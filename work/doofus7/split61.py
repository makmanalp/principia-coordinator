import sys; sys.path.insert(0,"<repo>/work/doofus7")
from floor import *
h0=Fr(-2,3); B=(Fr(82),Fr(288))
lam=14155776; cst=289723186
C=(Fr(cst+lam*82),Fr(lam*288))
KREQ[0]=0
FB=foot(B,h0); nb=norm(FB)
print('caller Foot balls (h mod 3^m):',len(nb),'density',dens(nb),'= %d/3^%d'%(dens(nb)*3**max(m for _,m in nb),max(m for _,m in nb)),'kreq',KREQ[0])
print('  ',sorted(nb,key=lambda x:x[1]))
KREQ[0]=0
LC=low(C,h0)
print('helper LowDonors hits:',len(LC),'kreq',KREQ[0])
for b,tg in sorted(LC,key=lambda x:x[0][1])[:40]: print('   ',b,tg)
nl=norm(LC)
# which caller balls are covered
def covered(ball,cover):
    r,m=ball
    # exact measure of ball covered by union of cover balls (cover normalized/disjoint)
    tot=Fr(0)
    for r2,m2 in cover:
        if m2<=m:
            if (r-r2)%3**m2==0: return Fr(1)
        elif (r2-r)%3**m==0: tot+=Fr(1,3**(m2-m))
    return tot
tot=Fr(0)
for bl in sorted(nb,key=lambda x:x[1]):
    f=covered(bl,nl); tot+=f*Fr(1,3**bl[1])
    print('  caller ball',bl,'covered fraction',f, float(f))
print('covered share of caller Foot set:',tot/dens(nb),float(tot/dens(nb)))
# also ExtraCheap check (old LowDonors) for control
print('control: helper in KNOWN gates:',[(b,t) for b,t in simple(C,KNOWN,h0,'known')][:3])
