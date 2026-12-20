from fractions import Fraction as Fr
B=Fr(121,4)
K=12
def isfive(t):
    while t%2==0: t//=2
    return t==-5
for t1 in range(-5,-400,-1):
    if t1%3==2: continue
    G=Fr(25) if isfive(t1) else Fr(49,2)
    z1=Fr(2*t1-1,3); h1=1+Fr(1,2*(-t1))
    f=[]
    for k1 in range(K):
        z2=(2**(k1+1)*z1-1)/3; h2=1+1/(2**(k1+1)*(-z1))
        if G*(h1*h2)**2>B: f.append((k1,))
        for k2 in range(K):
            h3=1+1/(2**(k2+1)*(-z2))
            if G*(h1*h2*h3)**2>B: f.append((k1,k2))
    if f: print(t1,len(f),f[:8])
