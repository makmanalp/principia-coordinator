import sys; sys.path.insert(0,"<repo>/work/doofus7")
from verify61 import *
from data import *
import re
c0,n,s,k=-37980696014,24,-3,66
r=cell(c0,n,s,k); lam=2**n*3**(-s)
hk=r['hk']; (Ba,Bb)=r['B']; (ca,cb)=r['c']
print('k',k,'hk',hk,'2^k',2**k)
print('B form',Ba,Bb); print('c form',ca,cb, 'c = %d*B + %d'%(lam,c0+110*lam), ca==lam*Ba+c0+110*lam)
print('arm1',r['arm1'][:2],'meet form',r['arm1'][2]); print('arm2',r['arm2'][:2],'meet form',r['arm2'][2])
hc_a=(ca-82)//288; hc_b=cb//288
print('h_c form',hc_a,hc_b,'h_c mod 2^17',hc_a%131072, 'slope mod 2^17',hc_b%131072,'live',live(hc_a),'h_c mod 8',hc_a%8)
print('c mod 2304',ca%2304,cb%2304,'c mod 9',ca%9,cb%9,'c mod 9437184',ca%9437184,cb%9437184,'raised',raised(ca))
S,C=1207959552,674009650
print('gate',ca%S==C,cb%S==0,'c<2^30B const',ca<2**30*Ba,'slope',cb<=2**30*Bb)
# receipt index
X='<repo>/work/amaretto18/src'
for nm in ('b41472_23140','b41472_12772'):
    gs=[g for kd,g,f in defs[nm] if kd=='Receipt'][0]
    print(nm,[(i,c,sl) for i,(c,sl) in enumerate(gs) if sl in (S,)],'file',[f for kd,g,f in defs[nm] if kd=='Receipt'])
print('caller: h even',hk%2==0,'B mod 576',Ba%576,'guard residue hk mod 2^17',hk%131072,live(hk))
print('replay',replay(c0,n,s,k,*r['arm1'][:2],*r['arm2'][:2],S,C,5000))
