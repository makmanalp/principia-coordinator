from fractions import Fraction as Fr
def T(x): return (3*x+1)/2 if x.numerator%2 else x/2
def weight(x,cap=10000):
    w=0;s=0
    while x!=-5:
        if x>=0 or x in (Fr(-1),Fr(-17)): return None
        w+= 1 if x.numerator%2 else -2
        x=T(x); s+=1
        if s>cap: raise Exception
    return w
ints={}
for t in range(1,400):
    w=weight(Fr(-t))
    if w is not None: ints[-t]=w
print(sorted(ints.items(),reverse=True)[:30])
def adm(z,w,d):
    twop=19-w-3*(3-d)
    if twop<0 or twop%2: return False
    p=twop//2
    a=z+Fr(2**(p+1),3**d)
    return a.denominator==1
B=Fr(121,4)
K=40
for t1,wt in sorted(ints.items(),reverse=True):
    if t1%3==2: continue
    G=Fr(t1*t1)*Fr(2)**wt
    z1=Fr(2*t1-1,3); h1=1+Fr(1,2*(-t1))
    fail2=[];fail3=[]
    for k1 in range(K):
        z2=(2**(k1+1)*z1-1)/3; h2=1+1/(2**(k1+1)*(-z1))
        w2=wt+1+1-2*k1
        if G*h1*h1*h2*h2>B: fail2.append((k1,adm(z2,w2,2)))
        for k2 in range(K):
            h3=1+1/(2**(k2+1)*(-z2))
            w3=w2+1-2*k2
            if G*(h1*h2*h3)**2>B:
                z3=(2**(k2+1)*z2-1)/3
                fail3.append((k1,k2,adm(z3,w3,3)))
    if fail2 or fail3:
        print(t1,wt,float(G),"L2fail",len(fail2),[f for f in fail2 if f[1]][:5],"L3fail",len(fail3),"adm",[f for f in fail3 if f[2]][:5], "maxk", max([f[0] for f in fail3]+[0]),max([f[1] for f in fail3]+[0]))
