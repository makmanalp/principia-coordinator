# delta-automaton: x' = 3^k x + d, start (2,-1) for x'=9x-1
def T(x): return x//2 if x%2==0 else (3*x+1)//2
from fractions import Fraction as Fr
def step(k,d,par):
    # d is a Fraction with odd denominator; parity = numerator parity
    dp=d.numerator&1
    if par==0:
        if dp==0: return k,d/2
        return k+1,(3*d+1)/2
    else:
        if dp==0: return k,(3*d+1-Fr(3)**k)/2
        return k-1,(d-Fr(3)**(k-1))/2
def phi(word,k=2,d=Fr(-1)):
    for p in word: k,d=step(k,d,p)
    return k,d
def word(x,j):
    w=[]
    for _ in range(j):
        w.append(x&1); x=T(x)
    return w,x
if __name__=="__main__":
    B=58558393396; n=(3**11*B+4607236)>>24
    for x,j in((B,31),(n,7)):
        w,v=word(x,j); k,d=2,Fr(-1); tr=[]
        y=x;y2=9*x-1
        for p in w:
            k,d=step(k,d,p); y=T(y); y2=T(y2); assert y2==3**k*y+d
            tr.append((k,d))
        print(x, ''.join(map(str,w)), tr)
