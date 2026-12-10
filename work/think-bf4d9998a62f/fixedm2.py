def T(x): return x//2 if x%2==0 else (3*x+1)//2
R,L,K=101941,18,7
def check(n,m,prof):
    A=3**n*m; X=2**n*m
    assert A%(1<<L)==R and A%8==5
    if prof: assert X%3**17==200
    y=(A-1)//4; z=y
    for _ in range(L-2): z=T(z)
    Q=2**(n-K)*m-1; q=Q
    for _ in range(n-K+L): q=T(q)
    return q==z and 1026*Q<16*X-14
# (1) fixed cofactor, dyadic class only: n = n0 mod 2^16
def dlog3(t,e):
    n=[c for c in range(2) if pow(3,c,8)==t%8]
    if not n: return None
    n=n[0]; per=2
    for j in range(4,e+1):
        M=1<<j
        n=[n+c*per for c in range(2) if pow(3,n+c*per,M)==t%M][0]; per*=2
    return n,per
for m in [5,7,13,23,29,101,12345677,3**40+2,10**30+7]:
    b=dlog3(R*pow(m,-1,1<<L)%(1<<L),L)
    if b is None: print(m,'mod 8 =',m%8,'-> A=5 mod 8 impossible'); continue
    n0,per=b; n=n0
    while n<41: n+=per
    print(m,'n =',n0,'mod',per,'verified at n=',n, check(n,m,False), 'and n+per', check(n+per,m,False) if n+per<140000 else 'skipped')
# (2) full profile at fixed n: m by CRT (m = 200*2^-n mod 3^17, m = R*3^-n mod 2^18)
import random
for n in [41,42,58,77,200,1001]:
    ok=True
    for t in range(10):
        M3=3**17; M2=1<<L
        r3=200*pow(2,-n,M3)%M3; r2=R*pow(3,-n,M2)%M2
        m=(r3*M2*pow(M2,-1,M3)+r2*M3*pow(M3,-1,M2))%(M2*M3)+M2*M3*random.randrange(10**6)
        ok&=check(n,m,True)
    print('n',n,'profile cofactors m = fixed class mod 2^18*3^17:',ok)
