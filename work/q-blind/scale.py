# 3x-1: T(m)=m/2 or (3m-1)/2.  Scaling S_j: P(3^j u) <-> P(u), u odd, 3 !| u, P = reaches 1.
def T(m): return m//2 if m%2==0 else (3*m-1)//2
CYC={1:1,5:5,7:5}
c=17
while True:
    CYC[c]=17; c=T(c)
    if c==17: break
print('17-cycle:',sorted(k for k,v in CYC.items() if v==17))
memo={}
def basin(m):
    path=[];x=m
    while x not in CYC and x not in memo:
        path.append(x); x=T(x)
    b=CYC.get(x) or memo[x]
    for y in path:
        if y<10**7: memo[y]=b
    return b
print('basin of 3^j, j=0..40:',''.join({1:'1',5:'5',17:'C'}[basin(3**j)] for j in range(41)))
print('j with 3^j reaching 1:',[j for j in range(1,60) if basin(3**j)==1])
res={}
for j in range(1,41):
    u=1; fails=0; first=None
    while first is None:
        if u%3 and (basin(3**j*u)==1)!=(basin(u)==1): first=u
        u+=2
    res[j]=first
print('smallest u with S_j false (P=reaches 1):',res)
for j in (1,10,19,35):
    u=res[j]; print('j',j,'u',u,'basin(u)',basin(u),'3^j u =',3**j*u,'basin',basin(3**j*u))
    N=10**5; cnt=sum(1 for u in range(1,N,2) if u%3 and (basin(3**j*u)==1)!=(basin(u)==1)); tot=sum(1 for u in range(1,N,2) if u%3)
    print('   failing units below 1e5:',cnt,'of',tot)
# mirrored nine rules of TernaryScalingImpliesCollatz on n=-m
def rule(n):
    if n%2==0: return 'even',n//2
    if n%4==1: return 'a',(3*n+1)//4
    if n%3==2: return 'b',(2*n-1)//3
    if n%8==7 and n%3: return 'c',(3*n-1)//4
    if n%3==0 and n%9: return 'd',n//3
    if n%9==0: return 'e',(n+1)//2
    if n%16==3: return 'f',(9*n+5)//16
    if n%9==4: return 'g1',(8*n-5)//9
    return 'g2',(2*n+1)//3
exc=[(m,)+rule(-m) for m in range(1,10**6) if not (-m<rule(-m)[1]<0)]
print('mirrored rules: sources m<1e6 with no descent:',[(m,nm,-y) for m,nm,y in exc][:20],len(exc))
