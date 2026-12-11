# Variable-clock receipt family of n-1892d11462: exact constants.  Bonehead6.
import sys
sys.path.insert(0,'<repo>/work/think-2d94ea18b658')
from t4 import *
sys.set_int_max_str_digits(0)
from fractions import Fraction as Fr
BL=dict(s=(15,4,5462,16471),e=(22,14,4947833,45119162),d=(19,8,118982,553111))
for m,o,q,q2 in BL.values(): assert q2==9*q+3**o-2**m
P0=2041573258; DL=1632586752
def consts(v):
    sg=Fr(81,32768); lam=Fr(4782969,4194304); mu=Fr(6561,524288)
    u=0
    while sg*lam**u*mu**v<64: u+=1
    M=0;O=0;q=0
    for b in ['s']+['e']*u+['d']*v:
        m,o,qb,_=BL[b]; q=3**o*q+2**M*qb; M+=m; O+=o
    assert M==15+22*u+19*v and O==4+14*u+8*v
    mod=3**(O+13)
    rhs=(3**O*P0+q-2**M*190963450)%mod
    assert rhs%9==0
    m2=3**(O+11)
    j=(rhs//9)*pow(2**(M+25),-1,m2)%m2
    return u,M,O,q,j
def member(v,h=None):
    u,M,O,q,j=consts(v)
    Q=3**(O+22); tau=(112019+177147*j)%Q
    if h is None: h=256*(Q.bit_length()+2)
    w=tau*pow(pow(2,h,Q),-1,Q)%Q
    if w%2==0: w+=Q
    assert w.bit_length()-1<=h//256
    t=2**h*w
    return dict(u=u,M=M,O=O,qW=q,j=j,h=h,w=w,t=t,B=(8192*t-34)//3,C0=(2**25*t-331858)//3**9,Q=Q)
def center(v):
    u,M,O,q,j=consts(v)
    Q=3**(O+22); tau=(112019+177147*j)%Q
    q3=O+21
    Bs=((8192*tau-34)//3)%3**q3 if (8192*tau-34)%3==0 else None
    return q3,Bs
if __name__=='__main__':
    for v in (1,2,3):
        u,M,O,q,j=consts(v); q3,Bs=center(v)
        print('v',v,'u',u,'M',M,'O',O,'j mod 27',j%27,'j bits',j.bit_length(),'q=O+21',q3,'center bits',Bs.bit_length(),'neg rep bits',(3**q3-Bs).bit_length(),'center mod 3^16',Bs%3**16,'mod 144',Bs%144)
