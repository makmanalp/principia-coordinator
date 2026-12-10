from fractions import Fraction as F
def word(x,steps):
    w=''
    for _ in range(steps):
        if x.numerator%2==0: x=x/2; w+='H'
        else: x=(3*x+1)/2; w+='O'
    return w,x
for (N,d,t1,t2) in [(-2304319,13,18,20),(-2444287,13,18,20),(-7191485,14,19,21),(-7611389,14,19,21)]:
    x=F(N,3**d)
    print(N,d,word(x,t1),word(9*x-1,t2), 'x mod 32 =',(N*pow(3**d,-1,32))%32)
