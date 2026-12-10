# Swap family for row 303: for k>=6, variants v in {0,1}, lower word W1 = P_v O^k HOHH, upper word W2 = Q_v O^(k-2) HOHOHO.
# Centre x = back_{W1}(1) in Z[1/3]; check 9x-1 = back_{W2}(1).  Then for each height a: helper
# H(n) = x + 2^s n / 3^d, s = a+1+|W1|, on the ternary class making H an integer bottom parent, and verify on integers:
# T^{|W1|}(H) = 1+2^(a+1) n = T(9B-1), T^{|W2|}(9H-1) = 1+2^(a-1) n = T(B), H<B, H in a bottom row.  Exact integers.
import sys, random
from fractions import Fraction as F
P=['OOHOOOOH','OOHOOOHO']; Q=['HOHOOHOHHH','HOHOOHHOHH']
def back(word,y):
    for c in reversed(word):
        y = 2*y if c=='H' else (2*y-1)/3
    return y
def Tm(x): return x//2 if x%2==0 else (3*x+1)//2
def it(x,t):
    for _ in range(t): x=Tm(x)
    return x
def bottom(H): return 224 if H%288==244 else 303 if H%144==91 else 314 if H%288==82 else 0
random.seed(1)
KMAX=int(sys.argv[1]); AMAX=int(sys.argv[2])
tot=0; fails=0; table={}
for k in range(2,KMAX+1):
    for v in (0,1):
        W1=P[v]+'O'*k+'HOHH'; W2=Q[v]+'O'*(k-2)+'HOHOHO'
        x=back(W1,F(1)); y=back(W2,F(1))
        pair = (9*x-1==y)
        d=0; den=x.denominator
        while den>1: den//=3; d+=1
        assert 3**d==x.denominator and d==W1.count('O')
        N=x.numerator; t1=len(W1); t2=len(W2)
        ratio=F(3*2**(1+t1),3**d)      # slope(H)/slope(B)
        if k<=8 or k==KMAX: print('k',k,'v',v,'pair',pair,'d',d,'t1',t1,'t2',t2,'ratio<1',ratio<1,float(ratio),'x mod 32',(N*pow(3**d,-1,32))%32)
        if not pair or ratio>=1: continue
        for a in range(4,AMAX+1):
            s=a+1+t1; m=3**d; mk=3**(d+2)
            r0=(-N*pow(2**s,-1,m))%m
            good=[]
            for r in range(r0,mk,m):
                n=r if r%2 else r+mk
                B3=1+2**a*n
                if B3%3 or (B3//3)%144!=91: continue
                H=(N+2**s*n)//m
                if not bottom(H): continue
                good.append(r)
            table[(k,v,a)]=len(good)
            for r in good:
                for _ in range(6):
                    n=r+mk*random.randrange(0,2**40)
                    if n%2==0: n+=mk
                    B=(1+2**a*n)//3; H=(N+2**s*n)//m
                    ok=(N+2**s*n)%m==0 and B%144==91 and bottom(H)==303 and 0<H<B and it(H,t1+2)==Tm(9*B-1) and it(H,t1)==1+2**(a+1)*n and it(9*H-1,t2)==1+2**(a-1)*n==Tm(B)
                    tot+=1; fails+= (not ok)
print('integer tests',tot,'fails',fails)
import collections
print('classes per (k,v,a):',collections.Counter(table.values()))
print('first affordable k:',min(k for (k,v,a) in table))
