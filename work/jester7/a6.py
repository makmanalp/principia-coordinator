import sys; sys.path.insert(0,"<repo>/work/jester7")
from orc import *
def ball1(v0,vS,label):
    F,Sh,info=classes_t(95159+177147*v0,177147*vS)
    f=mu(F); s=mu(Sh)
    print(f'{label}: v={v0}+{vS if vS<10**9 else "2^%d*%d"%((vS&-vS).bit_length()-1, vS>>((vS&-vS).bit_length()-1))}*z  Foot share {f}  Shield share {s} ({float(s):.6g}) gates {[(a,b,n) for a,b,_,n in info]}')
    return Sh
ball1(0,1,'whole Ball 1')
ball1(4,2**199,'BallOneTwoFloor caller')
ball1(0,2**167*3**20,'BallOneTwoFloor first')
ball1(3,2**159*3**25,'BallOneTwoFloor second')
ball1(1622,2**150,'MatchedPriceAnchors five / Opposite compFive source(3^13 t)')
ball1(1622,2**124,'OppositeAnchor compFiveReceiver')
ball1(110,1024,'ShortFloorReset synchronized')
# which v mod small are shield: smallest classes
R1=[x for x in R if x['name']=='b729_54'][0]
cl=sorted((cm,c0,tag,mb) for c0,cm,mb,tag in R1['cheap'])
print('Ball1 shield classes: count',len(cl),'smallest moduli:',[(c0,'mod 2^%d'%(cm.bit_length()-1),tag) for cm,c0,tag,mb in cl[:12]])
print('first Shield v in Ball 1:',[v for v in range(0,3000) if shield_point(95159+177147*v)][:20])
print('point check v=4,0,3,1622,110:',[bool(shield_point(95159+177147*v)) for v in (4,0,3,1622,110)])
