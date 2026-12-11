import sys; sys.path.insert(0,"<repo>/work/doofus7")
from floor import *
from collections import Counter
def why(aff,S,C,h0):
    al,be=aff; a=vi(S,2); e=val(al+be*h0-C,2)
    if e<a: return ('2',e-val(be,2),e)     # robust iff k > e - v2(be); e = modulus exponent needed is e+1
    return ('3',a-val(be,2),None) if cond(aff,S,C,h0) is None else ('hit',0,None)
def scan(aff,h0,label):
    st=Counter(); kmax=-99; emax=0; three=[]
    for tag,L in (('int',INT),('dir',DIR),('virt',VIRT)):
        for S,C,nm in L:
            t,kk,e=why(aff,S,C,h0); st[tag+t]+=1
            if t=='2': kmax=max(kmax,kk); emax=max(emax,e)
            else: three.append((tag,nm,C,S,vi(S,2),vi(S,3)))
    al,be=aff
    for (fc,fs),gs,bk in PAIRED:
        for gi,(gc,gsl) in enumerate(gs):
            t,kk,e=why(aff,gsl,gc,h0); st['called'+t]+=1
            if t=='2': kmax=max(kmax,kk); emax=max(emax,e); continue
            if t=='3': three.append(('called',bk,gi,gc,gsl,vi(gsl,2),vi(gsl,3))); continue
            x=cond(aff,gsl,gc,h0)
            aff2=(fc+fs*(al-gc)/gsl, fs*be/gsl)
            for S,C,nm in FOOT:
                t2,kk,e=why(aff2,S,C,h0); st['calledfoot'+t2]+=1
                if t2=='2': kmax=max(kmax,kk)
                elif t2=='3': three.append(('calledfoot',bk,gi,nm,C,S))
                else: three.append(('calledfoot-HIT?',bk,gi,nm,C,S,x,cond(aff2,S,C,h0)))
    print(label,dict(st),'k must exceed',kmax,'max 2-adic agreement e',emax)
    for x in three: print('    passes 2-adically:',x)
for h0 in map(int,sys.argv[1:]):
    h0=Fr(h0); B=(Fr(82),Fr(288))
    print('== h0',h0,'B0',82+288*h0, 'h0 mod 64',h0%64,'mod 32',h0%32)
    scan(B,h0,'LowDonors(B)')
    if h0%64==47:
        affp=(82+288*(4775+8192*(Fr(0)-1007)/1728), Fr(288*8192,1728))
        print('  image point B\' at h0:',affp[0]+affp[1]*h0)
        scan(affp,h0,'LowDonors(image)')
