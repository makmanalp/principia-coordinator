from fractions import Fraction as Fr
exec(open('explore.py').read().split('ints={}')[0])
B=Fr(121,4)
K=12
def h(Y): return 1+1/(2*Y)
for t1 in range(-5,-400,-1):
    if t1%3==2: continue
    TT=Fr(-t1); Y1s=[Fr(2*TT+1,3)*2**k for k in range(K)]
    f=[]
    for k1,Y1 in enumerate(Y1s):
        if 25*(h(TT)*h(Y1))**2>B*Fr(9,8)*0+B: f.append((k1,))
        for k2 in range(K):
            Y2=(2*Y1+1)/3*2**k2
            if 25*(h(TT)*h(Y1)*h(Y2))**2>B: f.append((k1,k2))
    if f: print(t1,weight(Fr(t1)),len(f),f[:10])
