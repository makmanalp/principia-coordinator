import sys; sys.path.insert(0,"<repo>/work/doofus7")
from diag import why
from floor import *
from collections import Counter
h0=Fr(-2,3); lam=14155776; cst=289723186
al,be=(Fr(cst+lam*82),Fr(lam*288))
fc,fs=517906,419904; gc,gsl=34919218,28311552
aff2=(fc+fs*(al-gc)/gsl, fs*be/gsl)
t0=aff2[0]+aff2[1]*h0
print('Foot point f(t) = %s + %s*h ; at anchor = %s ; v2(slope)=%d v3(slope)=%d'%(aff2[0],aff2[1],t0,val(aff2[1],2),val(aff2[1],3)))
st=Counter(); kmax=-99; three=[]
for S,C,nm in FOOT:
    t,kk,e=why(aff2,S,C,h0); st[t]+=1
    if t=='2': kmax=max(kmax,kk)
    else: three.append((nm,C,S,vi(S,2),vi(S,3),val(C-aff2[0],3)))
print(dict(st),'2-adic failures need k >',kmax)
for x in three: print('  2-adically compatible, 3-adically excluded for every h:',x)
