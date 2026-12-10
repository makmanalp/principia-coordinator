import random
K=196609
def replay(arm,r,n,path,t):
    k=r+3**n*t; B=10+144*k; x=B if arm=='L' else 9*B-1; g=0
    for ch in path:
        if ch in '012': continue
        if ch=='D': x*=2
        elif ch=='H': assert x%2==0; x//=2
        elif ch=='O': assert x%2==1; x=(3*x+1)//2
        elif ch=='I': assert x%3==2; x=(2*x-1)//3
        elif ch=='G': assert x%1296==89; x=(x+1)//9; assert x<B; g+=1
        elif ch=='U': assert x%144==10 and x<B; x=9*x-1; g+=1
    assert x>0 and K*x<=B
    return g
cases=[('U',19012877,16,'IDDIDII2I2ID1I2ID0I2122GHOHHHHHOHHOOHOHHHHIDDDDIDUIDDIDIIIIDI2022GHOHHOHHHOHOHHOOHHIDIDDIIIIDI201GHOHHOHHI'),
 ('L',30552,None,'HOHHIDIDID0I2ID1I0222GHOHHHHOOHHIDIIDI111GHOHHHH'),
 ('U',352663762231035044,37,'IDDIDII2I2I0I0I0I2I2I1I2I2I2I1I0I2I1I0I0I0I2I0I1I2I0I2I0I0I1I2I1I2I2I0I1I0I0I1I2I'),
 ('L',1429799528435,27,'HOHHIDIDI2I1I0I0I2I1I0I0I2I1I0I0I2I1I0I0I2I1I0I0I2I1I0I0I2I1I0I')]
for arm,r,n,path in cases:
    if n is None: n=sum(ch in '012' for ch in path)
    ts=list(range(100))+[random.getrandbits(b) for b in (64,500) for _ in range(50)]
    g=[replay(arm,r,n,path,t) for t in ts]
    print(arm,'k =',r,'mod 3^%d'%n,'gates',g[0],'replay ok on',len(ts),'t; z%3^n==0:',(35+512*r)%3**n==0,'; (2+32r)%3^n==0:',(2+32*r)%3**n==0)
