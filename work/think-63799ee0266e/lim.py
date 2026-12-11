import sys
sys.path.insert(0,'.')
from fam import *
D=517727
xs=Fr(118982,D)
ts=(3**9*xs+331858)/2**25
Bl=(8192*ts-34)/3
print('B_lim =',Bl,float(Bl),'den',Bl.denominator, 'den/D',Fr(Bl.denominator,D))
print('C0lim',xs,'t_lim',ts, float(ts))
def v3(n):
    if n==0: return 10**9
    k=0
    while n%3==0: n//=3;k+=1
    return k
for v in (1,2,3,5,8):
    q3,Bs=center(v)
    d=Bs*Bl.denominator-Bl.numerator
    print('v',v,'q',q3,'v3(B - B_lim)=',min(v3(d),q3))
