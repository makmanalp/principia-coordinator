import random
def T(x): return (3*x+1)//2 if x & 1 else x//2
def Tn(x,k):
    for _ in range(k): x=T(x)
    return x
random.seed(2); M=3**16; r81=46*pow(2**22,-1,81)%81; cnt=0
for V in range(10,201):
    wres=(1+3**12*r81)*pow(2**V,-1,M)%M; done=0
    while done<20:
        w=wres+M*random.randrange(1,10**6)
        if w%2==0 or (pow(3,V,4)*w)%4!=3: continue
        done+=1; n=((1<<V)*w-1)//3**12; k=(2**22*n-46)//162; B=82+288*k
        h1=3*2**21*n+148; h2=B-1728; h3=3*2**20*n-236
        q=3**(V-7)*w; assert q%4==1
        assert Tn(B,36)==Tn(9*h1-1,31) and Tn(h1,27)==Tn(9*h2-1,32)
        assert Tn(h2,V+28)==(q-1)//4 and Tn(9*B-1,V+28)==(3**8*q-1)//4
        t=3**V*w+1; V2=0
        while t%2==0: t//=2; V2+=1
        V2-=2; wp=t
        assert Tn(9*B-1,V+28+V2)==3**(V2+1)*wp-1
        if V2>=1: assert Tn(h3,V+22+V2)==wp
        cnt+=1
print("near half OK:",cnt)
