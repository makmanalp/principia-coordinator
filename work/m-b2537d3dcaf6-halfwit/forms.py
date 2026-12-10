from fractions import Fraction as F
def aff(w):
    l,b=F(1),F(0)
    for c in w:
        if c=='H': l,b=l/2,b/2
        elif c=='O': l,b=3*l/2,(3*b+1)/2
        elif c=='D': l,b=2*l,2*b
        elif c=='I': l,b=2*l/3,(2*b-1)/3
    return l,b
u2=F(-13,9)
for u3 in (F(-40),F(1,2),F(-58)):
    print("u3 =",u3)
    for w in ['I','','OOH','ID','OOHODDIIII','OOHODDIIIIDIDIDIII','O','OOHO','OOHODDIIIIDI','D','OOHODDIII','OO','OOHOO']:
        l,b=aff(w); x2=l*u2+b; x3=l*u3+b
        print(f"  {w or 'eps':20s} x = {l}*u + {b}   x2={x2}  x3={x3}   x3-x2={x3-x2}")
