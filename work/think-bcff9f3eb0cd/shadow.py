# Sanity check of the negative-shadow lemma (note for think-bcff9f3eb0cd).
# U = 3^E*m - 73.  Every ancestor y of U through a word with a <= E odd letters
# must satisfy  y >= P_a*(U+73)/73 - 1,  P_a = prod_{i<=a} (1 - 1/(6i-3)).
# Also: late words (a > E): the node z reached after exactly E odd letters (taken just
# after its E-th inverse odd step) satisfies z >= P_E*(U+73)/73 - 1.
from fractions import Fraction as F
import sys
def P(a):
    p=F(1)
    for i in range(1,a+1): p*=F(6*i-4,6*i-3)
    return p
def run(E,m,depth):
    U=3**E*m-73
    assert U%3==2
    Pc=[P(a) for a in range(0,depth+2)]
    worst=None; n=0
    stack=[(U,0,0)]
    while stack:
        x,j,a=stack.pop()
        if j==depth: continue
        # inverse even step
        stack.append((2*x,j+1,a))
        if x%3==2:
            y=(2*x-1)//3
            n+=1
            aa=a+1
            lim=Pc[min(aa,E)]*F(U+73,73)-1
            assert y>=lim,(E,m,j+1,aa,y)
            r=F(y,1)/F(U+73,73)
            if worst is None or r<worst[0]: worst=(r,j+1,aa)
            stack.append((y,j+1,aa))
    return n,float(worst[0]),worst[1:],float(Pc[min(E,depth)])
for E,m,d in [(6,2,26),(8,10,26),(12,4,27),(20,14,27),(30,2,27),(40,26,27)]:
    print(E,m,run(E,m,d))
# 73 is not periodic under N -> (3N-1)/2, N/2
N=73; seen=[]
while N not in seen:
    seen.append(N); N=(3*N-1)//2 if N%2 else N//2
print('enters cycle at',N,'orbit',seen)
