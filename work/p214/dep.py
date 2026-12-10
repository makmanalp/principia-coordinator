from fractions import Fraction as Fr
U={(46,144):'(2;1,3)',(244,288):'(2;2,4)',(28,288):'(2;2,5)',(568,576):'(2;3,5)',(91,144):'(3;0,3)',(118,288):'(3;1,3)',(82,288):'(3;1,4)',(460,576):'(3;2,5)',(10,144):'(2;1,4)=F'}
def cls(a,s):
    from math import gcd
    g=gcd(s,576); res={ (a+g*i)%576 for i in range(576//g)}
    out=set()
    for r in res:
        n=[nm for (rr,m),nm in U.items() if r%m==rr]
        out.add(n[0] if n else 'other(%d mod 576)'%r if g==576 else 'other')
    return out
def run(a,s,word,order):
    w=word if order else word[::-1]
    for L in w:
        if L=='D': a,s=2*a,2*s
        else:
            if a%3!=2 or s%3!=0: return None
            a,s=(2*a-1)//3,2*s//3
    return a,s
rows={'(2;1,4)':((10,144),(101,1458),'IDIID'),'(2;1,3)':((190,144),(641,486),'IDII'),'(2;2,4)':((244,288),(1235,1458),'DDIIID'),'(2;3,5)':((568,576),(4313,4374),'DDIIIID'),'(3;0,3)':((91,144),(307,486),'DDDIIIDD'),'(3;1,3)':((118,288),(199,486),'DIDII')}
for nm,(B,v,w) in rows.items():
    for order in (1,0):
        r=run(*v,w,order)
        if r and r[0]%9==1 and r[1]%9==0:
            a,s=r; print(nm,'word',w,'L->R' if order else 'R->L','c=%d+%dk'%(a,s),'c/B slope',Fr(s,B[1]),'c - ratio*B =',a-Fr(s,B[1])*B[0],'class',cls(a,s))
