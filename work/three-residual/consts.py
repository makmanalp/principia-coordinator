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
for v in (0,1):
    bP=-back(P[v],F(0))*729; bQ=-back(Q[v],F(0))*81
    print('v',v,'back_P(z)=(256 z - %s)/729'%bP,' back_Q(z)=(1024 z - %s)/81'%bQ, 'check bQ=bP-687:',bQ==bP-687)
    # integrality: 256 z ≡ bP mod 729
    print('   z ≡',(int(bP)*pow(256,-1,729))%729,'mod 729')
# smallest example a=4,k=6
a,k=4,6
for v in (0,1):
    W1=P[v]+'O'*k+'HOHH'; x=back(W1,F(1)); N=x.numerator; d=k+7; s=a+1+len(W1)
    m=3**d; mk=3**(d+2); r0=(-N*pow(2**s,-1,m))%m
    for r in range(r0,mk,m):
        n=r if r%2 else r+mk
        H=(N+2**s*n)//m; B=(1+2**a*n)//3
        if (1+2**a*n)%3==0 and B%144==91 and H%144==91:
            print('v',v,'N',N,'s',s,'class n ≡',r,'mod 3^%d'%(d+2),'n',n,'B',B,'H',H,'H<B',H<B, it(H,len(W1))==1+2**(a+1)*n, it(9*H-1,len(W1)+2)==1+2**(a-1)*n, 'height H', ((3*H-1)&-(3*H-1)).bit_length()-1)
