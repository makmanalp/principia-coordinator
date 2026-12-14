# Clock-averaged single bit, T+ versus reflected T- (stdlib, exact fractions).
# A_n = (1/(4n H_n)) sum_{h<4n} S_n(h) = sum_x (4n - 2 p_{4n}(x))/x / (4n H_n).
# Proved bound for T-:  A_n^- <= 1/2 - 1/log2(3) + 1/(2n).
from fractions import Fraction as F
import math
g=math.log2(3)
for n in (13,16,20,24,28):
    lo=-(-4**n//3**n); hi=-(-3*4**n//3**n); out=[]
    for d in (1,-1):
        num=F(0); Hn=F(0)
        for x in range(lo,hi):
            v=x; acc=0
            for h in range(4*n):
                acc+= -1 if v&1 else 1; v=(3*v+d)//2 if v&1 else v//2
            num+=F(acc,x); Hn+=F(1,x)
        out.append(float(num/Hn)/(4*n))
    print(n,'A+ = %+.5f  A- = %+.5f  bound for A-: %+.5f'%(out[0],out[1],0.5-1/g+1/(2*n)))
